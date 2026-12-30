import MsOne
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! entropy/window-entropy, §4.3: the length of the block of a uniform site. The relative entropy of the law of
V_w under Q_{w+h} with respect to its law under Q_w, by the chain rule along the path. -/
namespace Kol.Tr
open Finset Filter Topology
variable {h i j n w : ℕ} {u v : ℕ × ℕ}

lemma sig_deriv (t : ℝ) : HasDerivAt (fun t => Real.exp t/(1+Real.exp t))
    (Real.exp t/(1+Real.exp t)^2) t := by
  have p : 0 < 1+Real.exp t := by positivity
  have e := Real.hasDerivAt_exp t
  refine (e.div (e.const_add 1) p.ne').congr_deriv ?_
  congr 1; ring

lemma sig_mono : Monotone fun t : ℝ => t/4-Real.exp t/(1+Real.exp t) := by
  have d (t : ℝ) := ((hasDerivAt_id t).div_const 4).sub (sig_deriv t)
  refine monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => ?_
  have e := (d t).deriv
  change 0 ≤ deriv (fun t : ℝ => t/4-Real.exp t/(1+Real.exp t)) t
  refine le_of_le_of_eq ?_ e.symm
  have p := Real.exp_pos t
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (Real.exp t-1)]

/-- The second derivative of log(1+e^t) is at most 1/4. -/
lemma soft (x y : ℝ) : Real.log (1+Real.exp y) ≤
    Real.log (1+Real.exp x)+Real.exp x/(1+Real.exp x)*(y-x)+(y-x)^2/8 := by
  let f : ℝ → ℝ := fun y => Real.exp x/(1+Real.exp x)*(y-x)+(y-x)^2/8-Real.log (1+Real.exp y)
  have d (t : ℝ) : HasDerivAt f (Real.exp x/(1+Real.exp x)+(t-x)/4-Real.exp t/(1+Real.exp t)) t := by
    have p : 0 < 1+Real.exp t := by positivity
    have l := (hasDerivAt_id t).sub_const x
    refine (((l.const_mul (Real.exp x/(1+Real.exp x))).add ((l.pow 2).div_const 8)).sub
      (((Real.hasDerivAt_exp t).const_add 1).log p.ne')).congr_deriv ?_
    simp only [id]; ring
  have c : Continuous f := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have key : f x ≤ f y := by
    rcases le_total x y with l | l
    · refine monotoneOn_of_deriv_nonneg (convex_Ici x) c.continuousOn
        (fun t _ => (d t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) Set.self_mem_Ici l l
      rw [interior_Ici] at ht
      have := sig_mono (le_of_lt ht)
      dsimp only at this
      rw [(d t).deriv]; linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Iic x) c.continuousOn
        (fun t _ => (d t).differentiableAt.differentiableWithinAt) (fun t ht => ?_) l Set.self_mem_Iic l
      rw [interior_Iic] at ht
      have := sig_mono (le_of_lt ht)
      dsimp only at this
      rw [(d t).deriv]; linarith
  simp only [f,sub_self,mul_zero] at key
  linarith

/-- The relative entropy of two choices is at most the square of the change of the log-odds, over 8. -/
lemma two_point {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a*((Real.log a-Real.log (a+b))-(Real.log c-Real.log (c+e)))+
      b*((Real.log b-Real.log (a+b))-(Real.log e-Real.log (c+e))) ≤
    (a+b)*((Real.log a-Real.log b-(Real.log c-Real.log e))^2/8) := by
  have ex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.exp (Real.log a-Real.log b) = a/b := by
    rw [Real.exp_sub,Real.exp_log ha,Real.exp_log hb]
  have lg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log (1+a/b) = Real.log (a+b)-Real.log b := by
    rw [← Real.log_div (by positivity) hb.ne']
    congr 1; field_simp; ring
  have s := soft (Real.log a-Real.log b) (Real.log c-Real.log e)
  rw [ex ha hb,ex hc he,lg ha hb,lg hc he] at s
  have q : a/b/(1+a/b) = a/(a+b) := by field_simp; ring
  rw [q] at s
  have := mul_le_mul_of_nonneg_left s (show 0 ≤ a+b by positivity)
  have r : (a+b)*(a/(a+b)*(Real.log c-Real.log e-(Real.log a-Real.log b))) =
      a*(Real.log c-Real.log e-(Real.log a-Real.log b)) := by field_simp
  rw [mul_add,mul_add,r] at this
  linarith

/-- The log-odds of the left part after a more expansions. -/
noncomputable def lo (v : ℕ × ℕ) (a : ℕ) : ℝ := Real.log (L a (lc v))-Real.log (L a (rc v))

lemma lo_step (hv : Pc v) (s : Sp v) (i : ℕ) : |lo v (i+1)-lo v i| ≤ gp v i/2 := by
  obtain ⟨l,r⟩ := sp_pc hv s
  have l1 := L_pos l i
  have r1 := L_pos r i
  have fl := abs_le.1 (F_abs l i)
  have fr := abs_le.1 (F_abs r i)
  have e {c : ℕ × ℕ} (hc : Pc c) : Real.log (L (i+1) c) =
      Real.log (L i c)+Real.log (3+F i c)-Real.log 2 := by
    have := abs_le.1 (F_abs hc i)
    rw [L_growth hc,Real.log_div (mul_pos (by linarith [L_pos hc i]) (by linarith)).ne' (by norm_num),
      Real.log_mul (by linarith [L_pos hc i]) (by linarith)]
  have half {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) : Real.log x-Real.log y ≤ |x-y|/2 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < x/y by apply div_pos <;> linarith)
    have g : x/y-1 = (x-y)/y := by rw [sub_div,div_self (by linarith)]
    rw [g] at this
    refine this.trans ?_
    calc _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hy
  have a1 := half (show 2 ≤ 3+F i (lc v) by linarith) (show 2 ≤ 3+F i (rc v) by linarith)
  have a2 := half (show 2 ≤ 3+F i (rc v) by linarith) (show 2 ≤ 3+F i (lc v) by linarith)
  rw [add_sub_add_left_eq_sub] at a1 a2
  rw [abs_sub_comm (F i (rc v))] at a2
  unfold lo gp
  rw [ite_eq_left s,e l,e r,abs_le]
  constructor <;> linarith

lemma lo_far (hv : Pc v) (s : Sp v) (r h : ℕ) : |lo v (r+h)-lo v r| ≤ (∑ i ∈ Ico r (r+h), gp v i)/2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have := lo_step hv s (r+h)
    have := abs_add_le (lo v (r+h+1)-lo v (r+h)) (lo v (r+h)-lo v r)
    rw [sub_add_sub_cancel] at this
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega)]
    linarith

/-- The logarithm of the ratio of the law of V_j under Q_n to the law under Q_w. -/
noncomputable def ph (n w j : ℕ) (v : ℕ × ℕ) : ℝ :=
  Real.log (L (n-j) v)-Real.log (A n)-(Real.log (L (w-j) v)-Real.log (A w))

lemma ph_step (hj : j < w) :
    En (w+h) (j+1) (ph (w+h) w (j+1)) ≤ En (w+h) j (ph (w+h) w j)+
      En (w+h) j fun u => (∑ i ∈ Ico (w-1-j) (w-1-j+h), gp u i)^2/32 := by
  have an := A_pos (w+h)
  rw [← En_add]
  unfold En
  rw [sum_succ]
  refine sum_le_sum fun u hu => ?_
  have hv := row_pc hu
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_iff.2 hj)
  simp only [wq,ph]
  rw [show j.succ+r+h-(j+1) = r+h by omega,show j.succ+r-(j+1) = r by omega,
    show j.succ+r+h-j = r+h+1 by omega,show j.succ+r-j = r+1 by omega,show j.succ+r-1-j = r by omega,
    ← L_kids hv (r+h),← L_kids hv r]
  by_cases s : Sp u
  · obtain ⟨l,q⟩ := sp_pc hv s
    rw [kids_sp hv s,kids_sp hv s,kids_sp hv s]
    have t := two_point (show 0 < L (r+h) (lc u) by linarith [L_pos l (r+h)])
      (show 0 < L (r+h) (rc u) by linarith [L_pos q (r+h)])
      (show 0 < L r (lc u) by linarith [L_pos l r]) (show 0 < L r (rc u) by linarith [L_pos q r])
    have f := lo_far hv s r h
    unfold lo at f
    have f2 : (Real.log (L (r+h) (lc u))-Real.log (L (r+h) (rc u))-
        (Real.log (L r (lc u))-Real.log (L r (rc u))))^2/8 ≤
        (∑ i ∈ Ico r (r+h), gp u i)^2/32 := by
      have := pow_le_pow_left₀ (abs_nonneg _) f 2
      rw [sq_abs] at this
      linarith
    have t' := t.trans (mul_le_mul_of_nonneg_left f2 (by linarith [L_pos l (r+h),L_pos q (r+h)]))
    have t' := div_le_div_of_nonneg_right t' (show 0 ≤ A (j.succ+r+h) by linarith)
    refine le_trans (le_of_eq ?_) (add_le_add_right t'
      ((L (r+h) (lc u)+L (r+h) (rc u))/A (j.succ+r+h)*
        (Real.log (L (r+h) (lc u)+L (r+h) (rc u))-Real.log (A (j.succ+r+h))-
        (Real.log (L r (lc u)+L r (rc u))-Real.log (A (j.succ+r)))))) |>.trans (le_of_eq ?_)
    · ring
    · ring
  · rw [kids_ns s,kids_ns s,kids_ns s]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ?_
    exact div_nonneg (by linarith [L_pos ((mid_spec hv).2.2.2 s) (r+h)]) (by linarith)

/-- The chain rule: the relative entropy of the law of V_w under Q_{w+h} with respect to the law under Q_w. -/
theorem chain_rule (w h : ℕ) : En (w+h) w (ph (w+h) w w) ≤
    ∑ j ∈ range w, En (w+h) j fun u => (∑ i ∈ Ico (w-1-j) (w-1-j+h), gp u i)^2/32 := by
  have key : ∀ m ≤ w, En (w+h) m (ph (w+h) w m) ≤
      ∑ j ∈ range m, En (w+h) j fun u => (∑ i ∈ Ico (w-1-j) (w-1-j+h), gp u i)^2/32 := by
    intro m
    induction m with
    | zero =>
      intro _
      have : ph (w+h) w 0 root = 0 := by unfold ph A; simp
      unfold En
      rw [show row 0 = {root} from rfl,sum_singleton,this,mul_zero,sum_range_zero]
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      exact (ph_step (by omega)).trans (add_le_add_left (ih (by omega)) _)
  exact key w le_rfl

/-- 32·R_h, with the sum over r < w only. -/
noncomputable def RR (w h : ℕ) : ℝ := ∑ r ∈ range w, (∑ i ∈ Ico r (r+h), √(gt2 i))^2

lemma RR_nonneg (w h : ℕ) : 0 ≤ RR w h := sum_nonneg fun _ _ => sq_nonneg _

theorem ent_RR (w h : ℕ) : En (w+h) w (ph (w+h) w w) ≤ RR w h/32 := by
  refine (chain_rule w h).trans ?_
  have : RR w h = ∑ j ∈ range w, (∑ i ∈ Ico (w-1-j) (w-1-j+h), √(gt2 i))^2 :=
    (sum_range_reflect (fun r => (∑ i ∈ Ico r (r+h), √(gt2 i))^2) w).symm
  rw [this,sum_div]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  have wn := wq_nonneg (j := j) (w+h)
  have e : (En (w+h) j fun u => (∑ i ∈ Ico (w-1-j) (w-1-j+h), gp u i)^2/32) =
      nm (row j) (wq (w+h) j) (fun u => ∑ i ∈ Ico (w-1-j) (w-1-j+h), gp u i)^2/32 := by
    rw [nm_sq wn,sum_div]
    exact sum_congr rfl fun u _ => by ring
  rw [e]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ nm_nonneg ((nm_sum wn _ fun i u => gp u i).trans
    (sum_le_sum fun i _ => Real.sqrt_le_sqrt (le_gt2 (by omega) i))) 2) (by norm_num)

/-- The mean of the positive part exceeds the relative entropy by 1/e at most. -/
theorem ent_pos (w h : ℕ) : En (w+h) w (fun v => max 0 (ph (w+h) w w v)) ≤ RR w h/32+Real.exp (-1) := by
  have key : En (w+h) w (fun v => max 0 (ph (w+h) w w v)) ≤
      En (w+h) w (ph (w+h) w w)+∑ v ∈ row w, wq w w v*Real.exp (-1) := by
    unfold En
    rw [← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have p := row_pc hv
    have l1 := L_pos p h
    have l0 := L_pos p 0
    have a1 := A_pos (w+h)
    have a0 := A_pos w
    have w0 := wq_nonneg w v hv
    have e : wq (w+h) w v = wq w w v*Real.exp (ph (w+h) w w v) := by
      unfold wq ph
      rw [Nat.add_sub_cancel_left,Nat.sub_self,Real.exp_sub,Real.exp_sub,Real.exp_sub,
        Real.exp_log (by linarith),Real.exp_log (by linarith),Real.exp_log (by linarith),
        Real.exp_log (by linarith)]
      field_simp
    rw [e]
    dsimp only
    generalize ph (w+h) w w v = x
    have g := Real.add_one_le_exp (-x-1)
    have g2 : -x*Real.exp x ≤ Real.exp (-1) := by
      have := mul_le_mul_of_nonneg_right g (Real.exp_pos x).le
      rw [← Real.exp_add,show -x-1+x = -1 by ring] at this
      linarith
    have : Real.exp x*max 0 x ≤ Real.exp x*x+Real.exp (-1) := by
      rcases le_total 0 x with l | l
      · rw [max_eq_right l]; linarith [Real.exp_pos (-1)]
      · rw [max_eq_left l]; linarith
    have := mul_le_mul_of_nonneg_left this w0
    linarith
  rw [← sum_mul,wq_sum le_rfl,one_mul] at key
  linarith [ent_RR w h]

/-- **window-entropy, Lemma 7**, the first claim, for lam and constants with (4.1). -/
theorem lemma_seven {lam c C : ℝ} (l0 : 0 < lam) (c0 : 0 < c)
    (hA : ∀ i, c*lam^i ≤ A i ∧ A i ≤ C*lam^i) (w h : ℕ) :
    En (w+h) w (fun v => max 0 (Real.log (L h v/lam^h))) ≤ Real.log (2*C/c)+Real.exp (-1)+RR w h/32 := by
  have cC : c ≤ C := by have := hA 0; simp only [pow_zero,mul_one] at this; linarith
  have C0 : 0 < C := c0.trans_le cC
  have k0 : 0 ≤ Real.log (2*C/c) := Real.log_nonneg (by rw [le_div_iff₀ c0]; linarith)
  have key : En (w+h) w (fun v => max 0 (Real.log (L h v/lam^h))) ≤
      En (w+h) w fun v => Real.log (2*C/c)+max 0 (ph (w+h) w w v) := by
    refine En_mono fun v hv => ?_
    have p := row_pc hv
    have l1 := L_pos p h
    have l2 := L_pos p 0
    have l3 := L_le p 0
    have a1 := Real.log_le_log (by linarith [A_pos (w+h)]) (hA (w+h)).2
    have a2 := Real.log_le_log (by positivity) (hA w).1
    have a3 := Real.log_le_log (by linarith) l3
    rw [Real.log_mul C0.ne' (by positivity),Real.log_pow] at a1
    rw [Real.log_mul c0.ne' (by positivity),Real.log_pow] at a2
    rw [Real.log_div (by positivity) c0.ne',Real.log_mul (by norm_num) C0.ne'] at k0 ⊢
    have : Real.log (L h v/lam^h) ≤ Real.log 2+Real.log C-Real.log c+ph (w+h) w w v := by
      unfold ph
      rw [Real.log_div (by linarith) (by positivity),Real.log_pow,Nat.add_sub_cancel_left,Nat.sub_self]
      push_cast at a1
      rw [zero_add,pow_one] at a3
      linarith
    have m1 := le_max_left 0 (ph (w+h) w w v)
    have m2 := le_max_right 0 (ph (w+h) w w v)
    exact max_le (by linarith) (by linarith)
  rw [En_add,En_const (by omega)] at key
  linarith [ent_pos w h]

/-- (C₂): Σ (1+a)²·γ_a² is finite. -/
def C2 : Prop := Summable fun a : ℕ => (1+(a:ℝ))^2*gt2 a

/-- (C₂) implies (C). -/
theorem C2.cc (h : C2) : CC := h.of_nonneg_of_le (fun a => mul_nonneg (wt_pos a).le (gt2_nonneg a))
  fun a => mul_le_mul_of_nonneg_right (by
    rw [wt_eq]
    exact mul_le_of_le_one_right (sq_nonneg _) (wts_half.one a)) (gt2_nonneg a)

/-- **Lemma 7**, R_h ≤ G₂/2 under (C₂). -/
theorem RR_two (hC : C2) (w h : ℕ) : RR w h/32 ≤ (∑' a : ℕ, (1+(a:ℝ))^2*gt2 a)/2 := by
  have H := hardy wts_two (γ := fun a => √(gt2 a)) (fun a => Real.sqrt_nonneg _) (w+h)
  have e : ∑ a ∈ range (w+h), (1+(a:ℝ))^2*1*√(gt2 a)^2 ≤ ∑' a : ℕ, (1+(a:ℝ))^2*gt2 a := by
    rw [sum_congr rfl fun a _ => by rw [mul_one,Real.sq_sqrt (gt2_nonneg a)]]
    exact hC.sum_le_tsum _ fun a _ => mul_nonneg (sq_nonneg _) (gt2_nonneg a)
  have : RR w h ≤ ∑ r ∈ range (w+h), 1*(∑ a ∈ Ico r (w+h), √(gt2 a))^2 := by
    refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.le_add_right w h)) fun r _ _ => by positivity)
    have hr := mem_range.1 hr
    rw [one_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico_right (by omega)) fun _ _ _ => Real.sqrt_nonneg _) 2
  linarith

/-- The tail of G_{3/2}. -/
noncomputable def tl (D : ℕ) : ℝ := ∑' a, wt (a+D)*gt2 (a+D)

lemma tl_lim : Tendsto tl atTop (𝓝 0) := tendsto_sum_nat_add fun a => wt a*gt2 a
lemma wg_nonneg (a : ℕ) : 0 ≤ wt a*gt2 a := mul_nonneg (wt_pos a).le (gt2_nonneg a)
lemma tl_ge (hC : CC) (D N : ℕ) : ∑ a ∈ Ico D N, wt a*gt2 a ≤ tl D := by
  rw [sum_Ico_eq_sum_range]
  have := ((summable_nat_add_iff D).2 hC).sum_le_tsum (range (N-D)) fun a _ => wg_nonneg (a+D)
  simpa only [tl,Nat.add_comm D] using this
lemma tl_le (hC : CC) (D : ℕ) : tl D ≤ tl 0 := by
  have := hC.sum_add_tsum_nat_add D
  have := sum_nonneg fun a (_ : a ∈ range D) => wg_nonneg a
  unfold tl
  simp only [Nat.add_zero]
  linarith

lemma RR_low (hC : CC) (D h : ℕ) : ∑ r ∈ range h, (∑ i ∈ Ico r (r+h), √(gt2 i))^2 ≤
    16*(∑ a ∈ range D, (1+(a:ℝ))^2*gt2 a+√(2*h)*tl D) := by
  have H := hardy wts_two (γ := fun a => √(gt2 a)) (fun a => Real.sqrt_nonneg _) (2*h)
  have g0 (a : ℕ) : 0 ≤ (1+(a:ℝ))^2*gt2 a := mul_nonneg (sq_nonneg _) (gt2_nonneg a)
  have e : ∑ a ∈ range (2*h), (1+(a:ℝ))^2*1*√(gt2 a)^2 ≤
      ∑ a ∈ range D, (1+(a:ℝ))^2*gt2 a+√(2*h)*tl D := by
    rw [sum_congr rfl fun a _ => by rw [mul_one,Real.sq_sqrt (gt2_nonneg a)]]
    have s : range (2*h) ⊆ range D ∪ Ico D (2*h) := fun a ha => by
      have := mem_range.1 ha
      rw [mem_union,mem_range,mem_Ico]; omega
    refine (sum_le_sum_of_subset_of_nonneg s fun a _ _ => g0 a).trans ?_
    rw [sum_union (disjoint_left.2 fun a h1 h2 => by
      have := mem_range.1 h1; have := mem_Ico.1 h2; omega)]
    refine add_le_add_right ?_ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tl_ge hC D (2*h)) (Real.sqrt_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (gt2_nonneg a)
    have q : √(1+(a:ℝ)) ≤ √(2*h) := Real.sqrt_le_sqrt (by
      have := (mem_Ico.1 ha).2
      exact_mod_cast (by omega : 1+a ≤ 2*h))
    have p : 0 < √(1+(a:ℝ)) := by positivity
    rw [wt_eq,mul_left_comm,mul_one_div]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div p).2 q)
  refine le_trans ?_ (H.trans (mul_le_mul_of_nonneg_left e (by norm_num)))
  refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show h ≤ 2*h by omega)) fun r _ _ => by positivity)
  have hr := mem_range.1 hr
  rw [one_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico_right (by omega)) fun _ _ _ => Real.sqrt_nonneg _) 2

lemma RR_high (hC : CC) (w h : ℕ) : ∑ r ∈ Ico h w, (∑ i ∈ Ico r (r+h), √(gt2 i))^2 ≤ √h*tl h := by
  have t0 : 0 ≤ tl h := tsum_nonneg fun a => wg_nonneg (a+h)
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · simp
  have h1 : (0:ℝ) < h := by exact_mod_cast h0
  have one (r : ℕ) : (∑ i ∈ Ico r (r+h), √(gt2 i))^2 ≤ h*∑ i ∈ range h, gt2 (r+i) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [card_range]
    congr 1
    exact sum_congr rfl fun i _ => Real.sq_sqrt (gt2_nonneg _)
  refine (sum_le_sum fun r _ => one r).trans ?_
  rw [← mul_sum,sum_comm]
  have sh : ∀ i ∈ range h, ∑ r ∈ Ico h w, gt2 (r+i) ≤ ∑ a ∈ Ico h (w+h), gt2 a := fun i hi => by
    have hi := mem_range.1 hi
    rw [sum_Ico_add' gt2 h w i]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) (by omega)) fun a _ _ => gt2_nonneg a
  have s := sum_le_sum sh
  rw [sum_const,card_range,nsmul_eq_mul] at s
  refine (mul_le_mul_of_nonneg_left s h1.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tl_ge hC h (w+h)) (Real.sqrt_nonneg _))
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (gt2_nonneg a)
  have ha : (h:ℝ) ≤ 1+a := by exact_mod_cast (by have := (mem_Ico.1 ha).1; omega : h ≤ 1+a)
  have : (h:ℝ)^(3/2:ℝ) ≤ wt a := Real.rpow_le_rpow h1.le ha (by norm_num)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _))
  rw [Real.sqrt_eq_rpow,← Real.rpow_add h1,show (1/2:ℝ)+3/2 = (2:ℕ) by norm_num,Real.rpow_natCast,sq]

/-- **Lemma 7**, R_h = o(√h) under (C), uniformly in w. -/
theorem RR_half (hC : CC) {η : ℝ} (hη : 0 < η) : ∃ K, 0 ≤ K ∧ ∀ w h, RR w h ≤ η*√h+K := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 (tl_lim.eventually_lt_const (show 0 < η/64 by positivity))
  have t0 (D : ℕ) : 0 ≤ tl D := tsum_nonneg fun a => wg_nonneg (a+D)
  have g0 : 0 ≤ ∑ a ∈ range D, (1+(a:ℝ))^2*gt2 a :=
    sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (gt2_nonneg a)
  refine ⟨16*∑ a ∈ range D, (1+(a:ℝ))^2*gt2 a+√D*tl 0,by have := t0 0; positivity,fun w h => ?_⟩
  have low := RR_low hC D h
  have high := RR_high hC w h
  have sh := Real.sqrt_nonneg (h:ℝ)
  have split : RR w h ≤ ∑ r ∈ range h, (∑ i ∈ Ico r (r+h), √(gt2 i))^2+
      ∑ r ∈ Ico h w, (∑ i ∈ Ico r (r+h), √(gt2 i))^2 := by
    rw [← sum_union (disjoint_left.2 fun a h1 h2 => by
      have := mem_range.1 h1; have := mem_Ico.1 h2; omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => sq_nonneg _
    have := mem_range.1 ha
    rw [mem_union,mem_range,mem_Ico]; omega
  have s2 : √(2*h) ≤ 2*√h := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩) sh
  have l1 : √(2*h)*tl D ≤ 2*√h*(η/64) :=
    mul_le_mul s2 (hD D le_rfl).le (t0 D) (by positivity)
  have l2 : √h*tl h ≤ √h*(η/64)+√D*tl 0 := by
    rcases le_total D h with l | l
    · have := mul_le_mul_of_nonneg_left (hD h l).le sh
      have := mul_nonneg (Real.sqrt_nonneg (D:ℝ)) (t0 0)
      linarith
    · have := mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ).2 l)) (tl_le hC h) (t0 h)
        (Real.sqrt_nonneg _)
      have : 0 ≤ √h*(η/64) := by positivity
      linarith
  have : 0 ≤ √h*η := by positivity
  linarith

end Kol.Tr
