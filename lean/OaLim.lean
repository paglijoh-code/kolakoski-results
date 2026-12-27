import OaExp
import OaOrd

/-!
# relatives/odd-alphabet-complexity, Theorem 2: the limit function over every alphabet

For all 1 ≤ a < b and s ≥ 0 (the note writes t = −s).

* `Mk a b (-s) k`: the sum of L(v)^(-s) over the 2^k plain expansions of the letter b.
* `Sc a b c s k`: the sum of (|w| + c)^(-s) over generation k of the tree. `SS` is the case c = 2.
* `M_sub`: M(n+h) ≤ (3b)^s M(n) M(h), and `compare`: the comparison (4) of the note.
* `M_lim`, `S_lim`: the rates of both sums exist and equal `Ph a b s`.
* `Ph_props`: the limit function is log 2 at 0, continuous, convex, strictly decreasing in s and
  tends to −∞; it has exactly one zero d > 0.
-/

namespace Kol.Oa
open List Filter Topology

variable {a b : ℕ} {s : ℝ}

/-! ### Growth -/

lemma Rn_Ex (ha : 1 ≤ a) (hb : a < b) (v : List Bool) : ∀ {x}, Rn b x →
    Rn b (Ex a b x v) ∧ x.length+v.length ≤ (Ex a b x v).length := by
  induction v with
  | nil => intro x r; exact ⟨r,le_rfl⟩
  | cons q v ih =>
    intro x r
    obtain ⟨i1,i2⟩ := ih (Rn_ex ha hb q r.1)
    refine ⟨i1,?_⟩
    have := su_up ha hb x; have := r.pos
    rw [length_ex] at i2
    rw [Ex,length_cons]; omega

lemma ex_b (q : Bool) : (ex a b q [true]).length = b := by rw [ex_one,length_replicate]; rfl

lemma Rn_b (ha : 1 ≤ a) (hb : a < b) {v : List Bool} (h : 2 ≤ v.length) :
    Rn b (Ex a b [true] v) ∧ v.length ≤ (Ex a b [true] v).length := by
  rcases v with _ | ⟨q,_ | ⟨q',v⟩⟩
  · simp at h
  · simp at h
  · have r : Rn b (ex a b q' (ex a b q [true])) := Rn_ex ha hb q' (by rw [ex_b]; omega)
    obtain ⟨i1,i2⟩ := Rn_Ex ha hb v r
    exact ⟨i1,by have := r.1; simp only [length_cons,Ex]; omega⟩

lemma Ex_le (hb : a < b) (v : List Bool) : ∀ x, (Ex a b x v).length ≤ b^v.length*x.length := by
  induction v with
  | nil => intro x; simp [Ex]
  | cons q v ih =>
    intro x
    calc _ ≤ b^v.length*(ex a b q x).length := ih _
      _ ≤ b^v.length*(b*x.length) := Nat.mul_le_mul_left _ (by rw [length_ex]; exact (su_le hb x).2)
      _ = _ := by rw [length_cons,pow_succ]; ring

/-! ### The sums over plain expansions -/

lemma M_pos (ha : 1 ≤ a) (hb : a < b) (t : ℝ) (k : ℕ) : 0 < Mk a b t k :=
  Finset.sum_pos (fun v _ => Real.rpow_pos_of_pos (Ex_pos ha hb v) _)
    (Finset.card_pos.1 (by rw [card_bt]; positivity))

lemma M_zero (t : ℝ) : Mk a b t 0 = 1 := by simp [Mk,bt,Ex]
lemma M_one (t : ℝ) : Mk a b t 1 = 2*(b : ℝ)^t := by
  unfold Mk; rw [sum_bt]; simp only [bt,Finset.sum_singleton,Ex,ex_b]; ring
lemma M_two (t : ℝ) (k : ℕ) : Mk a b t k = ∑ v ∈ bt k, ((Ex a b [true] v).length : ℝ)^t := rfl

lemma M_step (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (k h : ℕ) :
    2^h*(((b : ℝ)^h)^(-s)*Mk a b (-s) k) ≤ Mk a b (-s) (k+h) ∧ Mk a b (-s) (k+h) ≤ 2^h*Mk a b (-s) k := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have c (F : List Bool → ℝ) : ∑ v ∈ bt k, ∑ _u ∈ bt h, F v = 2^h*∑ v ∈ bt k, F v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const,card_bt,nsmul_eq_mul]; push_cast; ring
  have e : Mk a b (-s) (k+h) = ∑ v ∈ bt k, ∑ u ∈ bt h, ((Ex a b (Ex a b [true] v) u).length : ℝ)^(-s) := by
    unfold Mk; rw [sum_conv]; simp only [Ex_append]
  constructor
  · rw [e,M_two,Finset.mul_sum,← c]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u hu => ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine anti (zero_lt_one.trans_le ?_) ?_ hs
    · exact_mod_cast (Ex_len ha hb [true] v).trans (Ex_len ha hb _ u)
    · have := Ex_le hb u (Ex a b [true] v)
      rw [(mem_bt _ _).1 hu] at this; exact_mod_cast this
  · rw [e,M_two,← c]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
    exact anti (Ex_pos ha hb v) (by exact_mod_cast Ex_len ha hb _ u) hs

lemma M_sub2 (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) {n : ℕ} (hn : 2 ≤ n) (h : ℕ) :
    Mk a b (-s) (n+h) ≤ (3*b : ℝ)^s*(Mk a b (-s) n*Mk a b (-s) h) := by
  rw [M_two _ (n+h),sum_conv,M_two _ n,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨r,-⟩ := Rn_b ha hb (v := v) (by rw [(mem_bt _ _).1 hv]; exact hn)
  obtain ⟨Φ,g,l⟩ := split (a := a) (b := b) (Ex a b [true] v)
  simp only [Ex_append]
  refine (key_Rn ha hb r hs g (fun u => by exact_mod_cast l u) h).trans_eq ?_
  ring

lemma C_ge (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) : 1 ≤ (3*b : ℝ)^s := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  exact Real.one_le_rpow (by linarith) hs

theorem M_sub (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (n h : ℕ) :
    Mk a b (-s) (n+h) ≤ (3*b : ℝ)^s*(Mk a b (-s) n*Mk a b (-s) h) := by
  have C := C_ge ha hb hs
  have z (h : ℕ) : Mk a b (-s) h ≤ (3*b : ℝ)^s*Mk a b (-s) h :=
    le_mul_of_one_le_left (M_pos ha hb _ _).le C
  rcases Nat.lt_or_ge n 2 with n2 | n2
  · rcases Nat.lt_or_ge h 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [zero_add,M_zero,one_mul]; exact z h
      · obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
        · rw [M_zero,mul_one]; exact z 1
        · refine (M_step ha hb hs 1 1).2.trans ?_
          have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
          have e : (3*b : ℝ)^s*(b : ℝ)^(-s) = 3^s := by
            rw [Real.mul_rpow (by norm_num) b0.le,mul_assoc,← Real.rpow_add b0,add_neg_cancel,
              Real.rpow_zero,mul_one]
          have t : (1 : ℝ) ≤ 3^s := Real.one_le_rpow (by norm_num) hs
          have m := M_pos ha hb (-s) 1
          calc 2^1*Mk a b (-s) 1 ≤ 2*3^s*Mk a b (-s) 1 := by nlinarith
            _ = (3*b : ℝ)^s*(2*(b : ℝ)^(-s)*Mk a b (-s) 1) := by rw [← e]; ring
            _ = _ := by rw [← M_one]
    · rw [add_comm,mul_comm (Mk a b (-s) n)]; exact M_sub2 ha hb hs h2 n
  · exact M_sub2 ha hb hs n2 h

lemma M_ge (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) (n : ℕ) : ((b : ℝ)^n)^(-s) ≤ Mk a b (-s) n := by
  have := (M_step ha hb hs 0 n).1
  rw [zero_add,M_zero,mul_one] at this
  refine le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) this

theorem M_lim_ex (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) : ∃ f,
    Tendsto (fun n : ℕ => Real.log (Mk a b (-s) n)/n) atTop (𝓝 f) ∧
    ∀ n : ℕ, 1 ≤ n → f ≤ Real.log ((3*b : ℝ)^s*Mk a b (-s) n)/n := by
  have C := C_ge ha hb hs
  have C0 : 0 < (3*b : ℝ)^s := by linarith
  have m := M_pos ha hb (-s)
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have b1 : (0 : ℝ) ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have sa : Subadditive fun n => Real.log ((3*b : ℝ)^s*Mk a b (-s) n) := by
    intro i j
    rw [← Real.log_mul (mul_pos C0 (m i)).ne' (mul_pos C0 (m j)).ne']
    refine Real.log_le_log (mul_pos C0 (m _)) ?_
    have := mul_le_mul_of_nonneg_left (M_sub ha hb hs i j) C0.le
    linarith
  have bd : BddBelow (Set.range fun n : ℕ => Real.log ((3*b : ℝ)^s*Mk a b (-s) n)/n) := by
    refine ⟨-(s*Real.log b),?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero,div_zero]
      have := mul_nonneg hs b1; linarith
    · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      change _ ≤ Real.log _/_
      rw [le_div_iff₀ n0]
      have := Real.log_le_log (Real.rpow_pos_of_pos (pow_pos b0 n) (-s))
        ((M_ge ha hb hs n).trans (le_mul_of_one_le_left (m n).le C))
      rw [Real.log_rpow (pow_pos b0 n),Real.log_pow] at this
      linarith
  refine ⟨sa.lim,?_,fun n hn => sa.lim_le_div bd (by omega)⟩
  refine rate_congr (k1 := ((3*b : ℝ)^s)⁻¹) (k2 := ((3*b : ℝ)^s)⁻¹) (by positivity)
    (fun n => mul_pos C0 (m n)) (fun n => ?_) (sa.tendsto_lim bd)
  rw [inv_mul_cancel_left₀ C0.ne']; exact ⟨le_rfl,le_rfl⟩

/-! ### Comparison with the tree -/

/-- The sum of (|w| + c)^(-s) over generation k of the tree. -/
noncomputable def Sc (a b : ℕ) (c s : ℝ) (k : ℕ) : ℝ := ∑ u ∈ bt k, ((ln a b u : ℝ)+c)^(-s)

lemma ln_Tx (u : List Bool) : ln a b u = (Tx a b [] u.reverse).length := by rw [ln_eq,rn_eq_Tx]

lemma Sc_Tx (c s : ℝ) (k : ℕ) : Sc a b c s k = ∑ u ∈ bt k, (((Tx a b [] u).length : ℝ)+c)^(-s) := by
  unfold Sc; simp only [ln_Tx]
  exact good_reverse k fun u => (((Tx a b [] u).length : ℝ)+c)^(-s)

lemma SS_Sc (ha : 1 ≤ a) (hb : a < b) (s : ℝ) (k : ℕ) : SS a b s k = Sc a b 2 s k := SS_eq ha hb s k

lemma S_pos {c : ℝ} (hc : 0 < c) (s : ℝ) (k : ℕ) : 0 < Sc a b c s k :=
  Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (by positivity) _)
    (Finset.card_pos.1 (by rw [card_bt]; positivity))

lemma S_le (ha : 1 ≤ a) (hb : a < b) {c : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (k : ℕ) :
    Sc a b c s (k+1) ≤ 2*Mk a b (-s) k := by
  have o (q : Bool) : ∑ u ∈ bt k, (((Tx a b (Q a b q []) u).length : ℝ)+c)^(-s) ≤ Mk a b (-s) k := by
    obtain ⟨Φ,g,l⟩ := split_tree (a := a) (b := b) (Q a b q [])
    have n1 := (Rn_Q ha hb q []).pos
    refine (key ha hb n1 g hs (fun u => ?_) k).trans ?_
    · have : ((∑ i ∈ Finset.range ((Q a b q []).count true), (Ex a b [true] (Φ i u)).length : ℕ) : ℝ) ≤
        ((Tx a b (Q a b q []) u).length : ℝ) := by exact_mod_cast l u
      linarith
    · refine mul_le_of_le_one_left (M_pos ha hb _ _).le ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast n1) (by linarith)
  rw [Sc_Tx,sum_bt,Finset.sum_add_distrib]
  have := o true; have := o false
  simp only [Tx]; linarith

lemma S_ge (ha : 1 ≤ a) (hb : a < b) {c : ℝ} (hc : 0 < c) : ∃ h, 1 ≤ h ∧ ∀ s, 0 ≤ s → ∀ k,
    ((b : ℝ)^h)^(-s)*Mk a b (-s) k ≤ Sc a b c s k := by
  obtain ⟨B,hB⟩ := exists_nat_ge (c+3+a)
  have B3 : 3 ≤ B := by have : (3 : ℝ) ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) a]
                        exact_mod_cast this
  have Ba : a ≤ B := by have : (a : ℝ) ≤ B := by linarith
                        exact_mod_cast this
  have Bc : c ≤ 2*B := by linarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨2*B+1,by omega,fun s hs k => ?_⟩
  have m1 := (M_step ha hb hs k (2*B+1)).1
  have m2 : Mk a b (-s) (k+(2*B+1)) ≤ 2^(2*B+1)*Sc a b c s k := by
    rw [add_comm k,M_two,sum_conv]
    have cs : ∑ v ∈ bt (2*B+1), Sc a b c s k = 2^(2*B+1)*Sc a b c s k := by
      rw [Finset.sum_const,card_bt,nsmul_eq_mul]; push_cast; rfl
    rw [← cs]
    refine Finset.sum_le_sum fun v hv => ?_
    have lv := (mem_bt _ _).1 hv
    obtain ⟨w,q,rfl⟩ : ∃ w q, v = w++[q] := ⟨v.dropLast,v.getLast (by intro e; simp [e] at lv),
      (dropLast_append_getLast _).symm⟩
    rw [length_append,length_singleton] at lv
    have ly := (Rn_b ha hb (v := w) (by omega)).2
    set y := Ex a b [true] w with ey
    have e : Ex a b [true] (w++[q]) = ex a b q (y.take B)++([]++
        ex a b (q ^^ (y.take B).length.bodd) (y.drop B)) := by
      rw [Ex_append,← ey,nil_append,← ex_app,take_append_drop]; rfl
    have l1 : (y.take B).length = B := by rw [length_take]; omega
    have l2 : B ≤ (y.drop B).length := by rw [length_drop]; omega
    have o := outer ha hb B3 Ba (f := ex a b q (y.take B)) (z := [])
      (g := ex a b (q ^^ (y.take B).length.bodd) (y.drop B))
    rw [Sc_Tx,← good_cr (a := a) (b := b) (ex a b q (y.take B)) k
      fun u => (((Tx a b [] u).length : ℝ)+c)^(-s)]
    refine Finset.sum_le_sum fun u _ => anti (by positivity) ?_ hs
    have := o u (true_mem_ex ha hb q (by omega))
      (by rw [length_ex]; exact l1.symm.le.trans (su_mono ha hb _)) (true_mem_ex ha hb _ (by omega))
      (by rw [length_ex]; exact l2.trans (su_mono ha hb _))
    rw [← e,← Ex_append] at this
    have : (((Tx a b [] (cr a b (ex a b q (y.take B)) u)).length : ℝ)+2*B) ≤
      (Ex a b [true] (w++[q]++u)).length := by exact_mod_cast this
    linarith
  exact le_of_mul_le_mul_left (m1.trans m2) (by positivity)

/-- The comparison (4) of the note, with t = −s. -/
theorem compare (ha : 1 ≤ a) (hb : a < b) {c : ℝ} (hc : 0 < c) : ∃ h, 1 ≤ h ∧ ∀ s, 0 ≤ s → ∀ k, 1 ≤ k →
    ((b : ℝ)^h)^(-s)*Mk a b (-s) k ≤ Sc a b c s k ∧ Sc a b c s k ≤ 2*Mk a b (-s) (k-1) ∧
    2*Mk a b (-s) (k-1) ≤ (b : ℝ)^s*Mk a b (-s) k := by
  obtain ⟨h,h1,H⟩ := S_ge ha hb hc
  refine ⟨h,h1,fun s hs k hk => ⟨H s hs k,?_,?_⟩⟩ <;> obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  · exact S_le ha hb hc.le hs k
  · have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have := mul_le_mul_of_nonneg_left (M_step ha hb hs k 1).1 (Real.rpow_nonneg b0.le s)
    rw [pow_one,pow_one] at this
    refine le_of_eq_of_le ?_ this
    rw [Nat.add_sub_cancel]
    have e : (b : ℝ)^s*(b : ℝ)^(-s) = 1 := by rw [← Real.rpow_add b0,add_neg_cancel,Real.rpow_zero]
    linear_combination (-(2*Mk a b (-s) k))*e

/-- Both sums are comparable, for every k. -/
lemma S_M (ha : 1 ≤ a) (hb : a < b) {c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) : ∃ k1 k2 : ℝ, 0 < k1 ∧ 0 < k2 ∧
    ∀ k, k1*Mk a b (-s) k ≤ Sc a b c s k ∧ Sc a b c s k ≤ k2*Mk a b (-s) k := by
  obtain ⟨h,-,H⟩ := S_ge ha hb hc
  obtain ⟨h',-,H'⟩ := compare ha hb hc
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  refine ⟨_,(b : ℝ)^s+c^(-s),by positivity,by positivity,fun k => ⟨H s hs k,?_⟩⟩
  have := M_pos ha hb (-s) k
  have p1 : 0 < (b : ℝ)^s := by positivity
  have p2 : 0 < c^(-s) := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [M_zero]; simp only [Sc,bt,Finset.sum_singleton]
    rw [show ln a b [] = 0 from rfl]; norm_num; exact p1.le
  · have := (H' s hs k hk).2.1.trans (H' s hs k hk).2.2
    nlinarith

theorem Sc_lim (ha : 1 ≤ a) (hb : a < b) {c : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => Real.log (Sc a b c s k)/k) atTop (𝓝 (Ph a b s)) ∧
    Tendsto (fun k : ℕ => Real.log (Mk a b (-s) k)/k) atTop (𝓝 (Ph a b s)) := by
  obtain ⟨f,l,-⟩ := M_lim_ex ha hb hs
  have g {c : ℝ} (hc : 0 < c) : Tendsto (fun k : ℕ => Real.log (Sc a b c s k)/k) atTop (𝓝 f) := by
    obtain ⟨k1,k2,p,-,h⟩ := S_M ha hb hc hs
    exact rate_congr p (M_pos ha hb _) h l
  have e : Ph a b s = f := by
    have := g (c := 2) (by norm_num)
    simp only [← SS_Sc ha hb] at this
    exact this.limUnder_eq
  rw [e]; exact ⟨g hc,l⟩

lemma Ph_le_M (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    Ph a b s ≤ Real.log ((3*b : ℝ)^s*Mk a b (-s) n)/n := by
  obtain ⟨f,l,h⟩ := M_lim_ex ha hb hs
  rw [tendsto_nhds_unique (Sc_lim ha hb zero_lt_two hs).2 l]; exact h n hn

/-! ### Properties of the limit function -/

noncomputable def La (b : ℕ) : ℝ := 1+1/(3*b)
lemma La_gt (hb : a < b) : 1 < La b := by
  have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  unfold La; have : (0 : ℝ) < 1/(3*b) := by positivity
  linarith

lemma ZZ_ge (ha : 1 ≤ a) (hb : a < b) (q : Bool) (s : List Bool) :
    La b*ZZ a b s ≤ ZZ a b (q::s) := by
  have b0 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have e : (ln a b s : ℝ) ≤ 3*b*(rn a b s).count true := by
    rw [ln_eq]
    cases s with
    | nil => simp [rn]
    | cons p s => exact_mod_cast (Rn_Q ha hb p (rn a b s)).2
  have f : (2*a+(ln a b s+(rn a b s).count true) : ℝ) ≤ ln a b (q::s) := by
    rw [ln_cons]
    have := su_up ha hb (rn a b s); rw [← ln_eq] at this
    exact_mod_cast Nat.add_le_add_left this (2*a)
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have g : 1/(3*b)*(ln a b s : ℝ) ≤ (rn a b s).count true := by
    rw [one_div_mul_eq_div,div_le_iff₀ (by linarith)]; linarith
  have g2 : 1/(3*b : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  unfold La ZZ; nlinarith

lemma ZZ_pow (ha : 1 ≤ a) (hb : a < b) (s : List Bool) :
    2*La b^s.length ≤ ZZ a b s ∧ ZZ a b s ≤ 2*(b : ℝ)^s.length := by
  have L := La_gt hb
  induction s with
  | nil => simp [ZZ,show ln a b [] = 0 from rfl]
  | cons q s ih =>
    have h1 := ZZ_ge ha hb q s; have h2 := (ZZ_le hb q s).1
    rw [length_cons,pow_succ,pow_succ]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ih.1 (by linarith : 0 ≤ La b)]
    · nlinarith [mul_le_mul_of_nonneg_left ih.2 (Nat.cast_nonneg (α := ℝ) b)]

lemma SS_add (ha : 1 ≤ a) (hb : a < b) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    SS a b (s+t) k ≤ (2*La b^k)^(-t)*SS a b s k ∧ (2*(b : ℝ)^k)^(-t)*SS a b s k ≤ SS a b (s+t) k := by
  have L := La_gt hb
  rw [SS_eq ha hb,SS_eq ha hb,Finset.mul_sum,Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun u hu => ?_ <;> have z := ZZ_two (a := a) (b := b) u <;>
    have p := ZZ_pow ha hb u <;> rw [(mem_bt _ _).1 hu] at p <;>
    rw [show -(s+t) = -t+-s by ring,Real.rpow_add (by linarith)] <;>
    refine mul_le_mul_of_nonneg_right (anti ?_ ?_ ht) (Real.rpow_nonneg (by linarith) _)
  · positivity
  · exact p.1
  · linarith
  · exact p.2

lemma rate_pow {x t : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) {A : ℝ} (hA : 0 < A) :
    Real.log ((2*x^k)^(-t)*A)/k = -(t*Real.log 2)/k-t*Real.log x+Real.log A/k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.log_mul (by positivity) hA.ne',Real.log_rpow (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_pow]
  field_simp; ring

lemma SS_pos (ha : 1 ≤ a) (hb : a < b) (s : ℝ) (k : ℕ) : 0 < SS a b s k := by
  rw [SS_Sc ha hb]; exact S_pos zero_lt_two s k

lemma SS_tend (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) :
    Tendsto (fun k : ℕ => Real.log (SS a b s k)/k) atTop (𝓝 (Ph a b s)) := by
  simp only [SS_Sc ha hb]; exact (Sc_lim ha hb zero_lt_two hs).1

lemma Ph_slope (ha : 1 ≤ a) (hb : a < b) (hs : 0 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    Ph a b (s+t) ≤ Ph a b s-t*Real.log (La b) ∧ Ph a b s-t*Real.log b ≤ Ph a b (s+t) := by
  have L := La_gt hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have z (x : ℝ) : Tendsto (fun k : ℕ => -(t*Real.log 2)/k-t*Real.log x+Real.log (SS a b s k)/k)
      atTop (𝓝 (Ph a b s-t*Real.log x)) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (-(t*Real.log 2))).sub_const
      (t*Real.log x)).add (SS_tend ha hb hs)
    refine this.trans_eq ?_
    congr 1; ring
  constructor
  · refine le_of_tendsto_of_tendsto (SS_tend ha hb (add_nonneg hs ht)) (z (La b)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← rate_pow (by linarith) hk (SS_pos ha hb s k)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (SS_pos ha hb _ k) (SS_add ha hb s ht k).1)
      (by positivity)
  · refine le_of_tendsto_of_tendsto (z b) (SS_tend ha hb (add_nonneg hs ht)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [← rate_pow b0 hk (SS_pos ha hb s k)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (by positivity) (SS_pos ha hb _ k))
      (SS_add ha hb s ht k).2) (by positivity)

lemma Ph_zero (ha : 1 ≤ a) (hb : a < b) : Ph a b 0 = Real.log 2 := by
  refine tendsto_nhds_unique (SS_tend ha hb le_rfl) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [SS_eq ha hb]
  simp only [neg_zero,Real.rpow_zero,Finset.sum_const,card_bt,nsmul_eq_mul,mul_one]
  push_cast; rw [Real.log_pow]; field_simp

lemma Ph_anti (ha : 1 ≤ a) (hb : a < b) : StrictAntiOn (Ph a b) (Set.Ici 0) := by
  intro x hx y _ xy
  have := (Ph_slope ha hb hx (sub_nonneg.2 xy.le)).1
  rw [add_sub_cancel] at this
  have := mul_pos (sub_pos.2 xy) (Real.log_pos (La_gt hb))
  linarith

lemma Ph_cont (ha : 1 ≤ a) (hb : a < b) : ContinuousOn (Ph a b) (Set.Ici 0) := by
  have b1 : (0 : ℝ) ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have L := Real.log_pos (La_gt hb)
  have : LipschitzOnWith (Real.toNNReal (Real.log b)) (Ph a b) (Set.Ici 0) := by
    refine LipschitzOnWith.of_le_add_mul _ fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ b1,Real.dist_eq]
    rcases le_total x y with h | h
    · have := (Ph_slope ha hb hx (sub_nonneg.2 h)).2
      rw [add_sub_cancel] at this
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 h)]; linarith
    · have := (Ph_slope ha hb hy (sub_nonneg.2 h)).1
      rw [add_sub_cancel] at this
      have := mul_nonneg (sub_nonneg.2 h) L.le
      have := mul_nonneg b1 (abs_nonneg (x-y))
      linarith
  exact this.continuousOn

lemma Ph_bot (ha : 1 ≤ a) (hb : a < b) : Tendsto (Ph a b) atTop atBot := by
  have L := Real.log_pos (La_gt hb)
  have t : Tendsto (fun s : ℝ => Real.log 2-s*Real.log (La b)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const L))
  refine tendsto_atBot_mono' _ ?_ t
  filter_upwards [eventually_ge_atTop 0] with s hs
  have := (Ph_slope ha hb le_rfl hs).1
  rwa [zero_add,Ph_zero ha hb] at this

lemma Ph_root (ha : 1 ≤ a) (hb : a < b) : ∃! d, 0 < d ∧ Ph a b d = 0 := by
  have l2 := Real.log_pos one_lt_two
  obtain ⟨S,S1,S2⟩ := ((Ph_bot ha hb).eventually_le_atBot 0).and (eventually_ge_atTop 0) |>.exists
  obtain ⟨d,hd,e0⟩ := intermediate_value_Icc' S2 ((Ph_cont ha hb).mono fun x hx => hx.1)
    (show (0 : ℝ) ∈ Set.Icc (Ph a b S) (Ph a b 0) from ⟨S1,by rw [Ph_zero ha hb]; exact l2.le⟩)
  have dp : 0 < d := by
    refine lt_of_le_of_ne hd.1 fun q => ?_
    rw [← q,Ph_zero ha hb] at e0; linarith
  exact ⟨d,⟨dp,e0⟩,fun y hy => (Ph_anti ha hb).injOn hy.1.le dp.le (hy.2.trans e0.symm)⟩

lemma Ph_convex (ha : 1 ≤ a) (hb : a < b) : ConvexOn ℝ (Set.Ici 0) (Ph a b) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_Ici 0,fun x hx y hy p q hp hq pq => ?_⟩
  have xy : 0 ≤ p • x+q • y := add_nonneg (mul_nonneg hp.le hx) (mul_nonneg hq.le hy)
  refine le_of_tendsto_of_tendsto (SS_tend ha hb xy)
    (((SS_tend ha hb hx).const_mul p).add ((SS_tend ha hb hy).const_mul q)) ?_
  refine Eventually.of_forall fun k => ?_
  have hc : (1/p).HolderConjugate (1/q) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_,by simpa using pq⟩
    rw [lt_div_iff₀ hp]; linarith
  have zp (u) : 0 < ZZ a b u := by have := ZZ_two (a := a) (b := b) u; linarith
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (bt k) (f := fun u => ZZ a b u^(-(p*x)))
    (g := fun u => ZZ a b u^(-(q*y))) hc (fun u _ => (Real.rpow_pos_of_pos (zp u) _).le)
    (fun u _ => (Real.rpow_pos_of_pos (zp u) _).le)
  have e1 (u) : ZZ a b u^(-(p*x))*ZZ a b u^(-(q*y)) = ZZ a b u^(-(p*x+q*y)) := by
    rw [← Real.rpow_add (zp u)]; congr 1; ring
  have e2 (u) {r z : ℝ} (hr : 0 < r) : (ZZ a b u^(-(r*z)))^(1/r) = ZZ a b u^(-z) := by
    rw [← Real.rpow_mul (zp u).le]; congr 1; field_simp
  simp only [e1,e2 _ hp,e2 _ hq,one_div_one_div,← SS_eq ha hb] at H
  have s1 := SS_pos ha hb x k; have s2 := SS_pos ha hb y k
  have l := Real.log_le_log (SS_pos ha hb _ k) H
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow s1,Real.log_rpow s2] at l
  change Real.log (SS a b (p*x+q*y) k)/k ≤ p*(Real.log (SS a b x k)/k)+q*(Real.log (SS a b y k)/k)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right l (by positivity)

/-- **Theorem 2**, the limit function: over every alphabet, with t = −s. -/
theorem Ph_props (ha : 1 ≤ a) (hb : a < b) :
    (∀ s, 0 ≤ s → Tendsto (fun k : ℕ => Real.log (Mk a b (-s) k)/k) atTop (𝓝 (Ph a b s))) ∧
    Ph a b 0 = Real.log 2 ∧ ContinuousOn (Ph a b) (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) (Ph a b) ∧
    StrictAntiOn (Ph a b) (Set.Ici 0) ∧ Tendsto (Ph a b) atTop atBot ∧ ∃! d, 0 < d ∧ Ph a b d = 0 :=
  ⟨fun _ hs => (Sc_lim ha hb zero_lt_two hs).2,Ph_zero ha hb,Ph_cont ha hb,Ph_convex ha hb,
    Ph_anti ha hb,Ph_bot ha hb,Ph_root ha hb⟩

end Kol.Oa
#print axioms Kol.Oa.compare
#print axioms Kol.Oa.Ph_props
