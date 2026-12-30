import TrType
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! first-conflict, Proposition 8: the condition in ordinary windows. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist Kol.Fr
variable {a b c h i j n r s x y : ℕ} {u v w : ℕ × ℕ}

/-- β(x, y], the bias of K(x, y]. -/
noncomputable def bet (x y : ℕ) : ℝ := (dd y-dd x)/((y:ℝ)-x)
/-- The mean absolute difference of the windows of 2^k letters and the first N letters. -/
noncomputable def wm (k N : ℕ) : ℝ := (∑ x ∈ Finset.range N, |bet x (x+2^k)-bet 0 N|)/N
/-- W(k). -/
noncomputable def Wn (k : ℕ) : ℝ := ⨆ N : {N : ℕ // 2^k ≤ N}, wm k N

lemma bet_seg (l : x ≤ y) : bet x y = (d (seg x y):ℝ)/(seg x y).length := by
  rw [bet,dd_seg l,length_seg,Nat.cast_sub l]

lemma bet_zero (x : ℕ) : bet 0 x = dd x/x := by
  have z : dd 0 = 0 := by have := dd_abs 0; simpa using this
  rw [bet,z,Nat.cast_zero,sub_zero,sub_zero]

lemma bet_abs (x y : ℕ) : |bet x y| ≤ 1 := by
  rcases le_total x y with l | l
  · rw [bet_seg l,abs_div,Nat.abs_cast]
    exact div_le_one_of_le₀ (DZ.Ray.abs_dR _) (Nat.cast_nonneg _)
  · have e : bet x y = bet y x := by unfold bet; rw [← neg_sub (dd x),← neg_sub (x:ℝ),neg_div_neg_eq]
    rw [e,bet_seg l,abs_div,Nat.abs_cast]
    exact div_le_one_of_le₀ (DZ.Ray.abs_dR _) (Nat.cast_nonneg _)

lemma wm_nonneg (k N : ℕ) : 0 ≤ wm k N := by unfold wm; positivity
lemma wm_le (k N : ℕ) : wm k N ≤ 2 := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
  refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => ?_).trans (by rw [Finset.card_range,nsmul_eq_mul,mul_comm])
  have := abs_sub (bet x (x+2^k)) (bet 0 N)
  linarith [bet_abs x (x+2^k),bet_abs 0 N]
lemma Wn_bdd (k : ℕ) : BddAbove (Set.range fun N : {N : ℕ // 2^k ≤ N} => wm k N) :=
  ⟨2,by rintro _ ⟨N,rfl⟩; exact wm_le k N⟩
lemma wm_Wn {k N : ℕ} (h : 2^k ≤ N) : wm k N ≤ Wn k := le_ciSup (Wn_bdd k) ⟨N,h⟩
instance (k : ℕ) : Nonempty {N : ℕ // 2^k ≤ N} := ⟨⟨_,le_rfl⟩⟩
lemma Wn_le_two (k : ℕ) : Wn k ≤ 2 := ciSup_le fun N => wm_le k N
lemma Wn_nonneg (k : ℕ) : 0 ≤ Wn k := (wm_nonneg k _).trans (wm_Wn (le_refl (2^k)))

/-- The discrepancy from the mean μ. -/
noncomputable def gg (μ : ℝ) (x : ℕ) : ℝ := dd x-μ*x

lemma gg_seg {μ : ℝ} (hμ : |μ| ≤ 1) (l : x ≤ y) : |gg μ y-gg μ x| ≤ 2*((y:ℝ)-x) := by
  have a := DZ.Ray.abs_dR (seg x y)
  rw [← dd_seg l,length_seg,Nat.cast_sub l] at a
  have p : (0:ℝ) ≤ y-x := by have : (x:ℝ) ≤ y := by exact_mod_cast l
                             linarith
  have b : |μ*((y:ℝ)-x)| ≤ y-x := by rw [abs_mul,abs_of_nonneg p]; nlinarith
  have c := abs_sub (dd y-dd x) (μ*((y:ℝ)-x))
  rw [show gg μ y-gg μ x = dd y-dd x-μ*((y:ℝ)-x) by unfold gg; ring]
  linarith

lemma gg_block (hv : Pc v) (h : ℕ) (μ : ℝ) :
    gg μ (P^[h] v.2)-gg μ (P^[h] v.1) = L h v*(F h v-μ) := by
  rw [mul_sub,mul_comm _ (F h v),FL hv]; unfold gg D L; ring

lemma gg_bet {μ : ℝ} (hn : 1 ≤ n) (x : ℕ) : gg μ (x+n)-gg μ x = n*(bet x (x+n)-μ) := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold gg bet; push_cast
  rw [add_sub_cancel_left]; field_simp; ring

/-! ### First bound -/

/-- One window against the blocks. -/
lemma window (h j : ℕ) {μ : ℝ} (hμ : |μ| ≤ 1) (hx : x+n ≤ N (j+h)) (hn : 1 ≤ n) :
    |gg μ (x+n)-gg μ x| ≤ (if x = 0 then 2 else 0)+2^(h+3)+
      ∑ v ∈ row j, if x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n then L h v*|F h v-μ| else 0 := by
  classical
  let cl : ℕ → ℕ := fun t => min (max t x) (x+n)
  have T := desc_sum root_pc j (fun t => gg μ (cl (P^[h] t)))
  have e1 : cl (P^[h] (P^[j] root.2)) = x+n := by
    have a : P^[h] (P^[j] root.2) = N (j+h) := it_add h j 2
    rw [a]; simp only [cl]; omega
  have e2 : cl (P^[h] (P^[j] root.1)) = max 1 x := by
    have a : P^[h] (P^[j] root.1) = 1 := by rw [it_add]; exact it_one _
    rw [a]; simp only [cl]; omega
  rw [e1,e2] at T
  have first : |gg μ (max 1 x)-gg μ x| ≤ if x = 0 then 2 else 0 := by
    split_ifs with c
    · subst c
      have := gg_seg hμ (show 0 ≤ 1 by omega)
      rw [show max 1 0 = 1 from rfl]
      refine this.trans (by norm_num)
    · rw [show max 1 x = x by omega,sub_self,abs_zero]
  have each : ∀ v ∈ row j, |gg μ (cl (P^[h] v.2))-gg μ (cl (P^[h] v.1))| ≤
      (if x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n then L h v*|F h v-μ| else 0)+
      ((if P^[h] v.1 ≤ x ∧ x < P^[h] v.2 then 2^(h+2) else 0)+
        if P^[h] v.1 ≤ x+n ∧ x+n < P^[h] v.2 then 2^(h+2) else 0) := by
    intro v hv
    have p := row_pc hv
    have l := (it_lt h).2 p.lt
    have q := L_pos p h
    have q' := L_le p h
    have t0 : (0:ℝ) < 2^(h+2) := by positivity
    have t1 : (2:ℝ)^(h+2) = 2*2^(h+1) := by ring
    have nn : 0 ≤ L h v*|F h v-μ| := mul_nonneg (by linarith) (abs_nonneg _)
    by_cases c : x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n
    · rw [ite_eq_left c,show cl (P^[h] v.2) = P^[h] v.2 by simp only [cl]; omega,
        show cl (P^[h] v.1) = P^[h] v.1 by simp only [cl]; omega,gg_block p,abs_mul,
        abs_of_nonneg (show 0 ≤ L h v by linarith)]
      have : (0:ℝ) ≤ (if P^[h] v.1 ≤ x ∧ x < P^[h] v.2 then 2^(h+2) else 0)+
        if P^[h] v.1 ≤ x+n ∧ x+n < P^[h] v.2 then 2^(h+2) else 0 := by
        split_ifs <;> linarith
      linarith
    rw [ite_eq_right c,zero_add]
    have cc : cl (P^[h] v.1) ≤ cl (P^[h] v.2) := by simp only [cl]; omega
    have g := gg_seg hμ cc
    have len : ((cl (P^[h] v.2):ℕ):ℝ)-cl (P^[h] v.1) ≤ L h v := by
      have : cl (P^[h] v.2)+P^[h] v.1 ≤ cl (P^[h] v.1)+P^[h] v.2 := by simp only [cl]; omega
      have : ((cl (P^[h] v.2)+P^[h] v.1:ℕ):ℝ) ≤ (cl (P^[h] v.1)+P^[h] v.2:ℕ) := Nat.cast_le.2 this
      push_cast at this; unfold L; linarith
    by_cases c1 : P^[h] v.1 ≤ x ∧ x < P^[h] v.2
    · rw [ite_eq_left c1]
      split_ifs <;> linarith
    by_cases c2 : P^[h] v.1 ≤ x+n ∧ x+n < P^[h] v.2
    · rw [ite_eq_right c1,ite_eq_left c2]; linarith
    rw [ite_eq_right c1,ite_eq_right c2,show cl (P^[h] v.1) = cl (P^[h] v.2) by simp only [cl]; omega,sub_self,
      abs_zero,add_zero]
  have cut (z : ℕ) : ∑ v ∈ row j, (if P^[h] v.1 ≤ z ∧ z < P^[h] v.2 then (2:ℝ)^(h+2) else 0) ≤ 2^(h+2) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have : ((row j).filter fun v => P^[h] v.1 ≤ z ∧ z < P^[h] v.2).card ≤ 1 := by
      refine Finset.card_le_one.2 fun u hu w hw => ?_
      obtain ⟨hu,u1,u2⟩ := Finset.mem_filter.1 hu
      obtain ⟨hw,w1,w2⟩ := Finset.mem_filter.1 hw
      exact img_one root_pc hu hw u1 u2 w1 w2
    have : (((row j).filter fun v => P^[h] v.1 ≤ z ∧ z < P^[h] v.2).card:ℝ) ≤ 1 := by exact_mod_cast this
    have q : (0:ℝ) < 2^(h+2) := by positivity
    nlinarith
  have s1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum each)
  change |∑ v ∈ desc j root, _| ≤ _ at s1
  rw [T,Finset.sum_add_distrib,Finset.sum_add_distrib] at s1
  have s2 := cut x
  have s3 := cut (x+n)
  have s4 := abs_add_le (gg μ (x+n)-gg μ (max 1 x)) (gg μ (max 1 x)-gg μ x)
  rw [sub_add_sub_cancel] at s4
  have : (2:ℝ)^(h+3) = 2^(h+2)+2^(h+2) := by ring
  linarith

/-- The windows against the bias of the row. -/
lemma windows (h j : ℕ) {X : ℕ} (hX : X+n ≤ N (j+h)) (hn : 1 ≤ n) :
    ∑ x ∈ Finset.range X, |gg (M (j+h)) (x+n)-gg (M (j+h)) x| ≤ 2+X*2^(h+3)+n*(Dl h*A (j+h)) := by
  classical
  refine (Finset.sum_le_sum fun x hx => window h j (M_abs _) (x := x) (n := n)
    (by have := Finset.mem_range.1 hx; omega) hn).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have a : ∑ x ∈ Finset.range X, (if x = 0 then (2:ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have b : ∑ x ∈ Finset.range X, ∑ v ∈ row j,
      (if x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n then L h v*|F h v-M (j+h)| else 0) ≤ n*(Dl h*A (j+h)) := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dev h j) (Nat.cast_nonneg n))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have l := (it_lt h).2 (row_pc hv).lt
    have c : ((Finset.range X).filter fun x => x ≤ P^[h] v.1 ∧ P^[h] v.2 ≤ x+n).card ≤ n := by
      refine (Finset.card_le_card (t := Finset.Ico (P^[h] v.1+1-n) (P^[h] v.1+1)) fun x hx => ?_).trans
        (by rw [Nat.card_Ico]; omega)
      have := (Finset.mem_filter.1 hx).2
      exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (mul_nonneg (by linarith [L_pos (row_pc hv) h])
      (abs_nonneg _))
  linarith

lemma row_two (hy : 2 ≤ y) : ∃ r, y ≤ N r ∧ A r ≤ 2*y := by
  rcases Nat.lt_or_ge y 3 with l | l
  · refine ⟨0,by change y ≤ 2; omega,?_⟩
    rw [A_zero]
    have : (2:ℝ) ≤ y := by exact_mod_cast hy
    linarith
  · obtain ⟨r,a,b⟩ := row_of l
    refine ⟨r+1,a,?_⟩
    have := A_double r
    have e := A_eq r
    have : (N r:ℝ) < y := by exact_mod_cast b
    linarith

/-- The first bound, with the integer powers. -/
theorem eight_one' (k : ℕ) : Wn k ≤ 8*Dl (k/2)+2^(k/2+4)/2^k := by
  refine ciSup_le fun ⟨X,hX⟩ => ?_
  change wm k X ≤ _
  set n := 2^k with hn
  set h := k/2 with hh
  have n1 : 1 ≤ n := Nat.one_le_two_pow
  obtain ⟨r,r1,r2⟩ := row_two (show 2 ≤ X+n by omega)
  have rh : h ≤ r := by
    have a := iter_two r 2
    have : 2^(k+1) ≤ 2^(r+1) := by
      calc 2^(k+1) = n+n := by rw [hn]; ring
        _ ≤ N r := by omega
        _ ≤ 2^r*2 := a
        _ = _ := by ring
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' rh
  have w := windows h j r1 n1
  have p := prefix_dev h j (show 1 ≤ X by omega) (by omega)
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast n1
  have nX : (n:ℝ) ≤ X := by exact_mod_cast hX
  have X0 : (0:ℝ) < X := by linarith
  have AX : A (j+h) ≤ 4*X := by push_cast at r2; linarith
  have D0 := Dl_nonneg h
  have DA : Dl h*A (j+h) ≤ Dl h*(4*X) := mul_le_mul_of_nonneg_left AX D0
  set μ := M (j+h)
  have B : |bet 0 X-μ| ≤ 4*Dl h+(2^(h+2)+2)/X := by
    have e : bet 0 X-μ = gg μ X/X := by
      rw [bet_zero]; unfold gg; rw [sub_div,mul_div_cancel_right₀ _ X0.ne']
    rw [e,abs_div,abs_of_pos X0,div_le_iff₀ X0,add_mul,div_mul_cancel₀ _ X0.ne']
    have g1 := dd_abs 1
    have g2 := M_abs (j+h)
    rw [show gg μ X = (dd X-dd 1-μ*(X-1))+dd 1-μ by unfold gg; ring]
    rw [Nat.cast_one] at g1
    rw [abs_le] at p g1 g2 ⊢
    constructor <;> linarith [p.1,p.2,g1.1,g1.2,g2.1,g2.2]
  have S : ∑ x ∈ Finset.range X, |bet x (x+n)-μ| ≤ (2+X*2^(h+3))/n+Dl h*(4*X) := by
    have e : ∀ x ∈ Finset.range X, |bet x (x+n)-μ| = |gg μ (x+n)-gg μ x|/n := fun x _ => by
      rw [gg_bet n1,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n by linarith)]; field_simp
    rw [Finset.sum_congr rfl e,← Finset.sum_div,div_le_iff₀ (by linarith),add_mul,
      div_mul_cancel₀ _ (by linarith)]
    nlinarith
  unfold wm
  rw [div_le_iff₀ X0]
  have T : ∑ x ∈ Finset.range X, |bet x (x+n)-bet 0 X| ≤
      ∑ x ∈ Finset.range X, |bet x (x+n)-μ|+X*|bet 0 X-μ| := by
    have : ∑ x ∈ Finset.range X, (|bet x (x+n)-μ|+|bet 0 X-μ|) = _ := Finset.sum_add_distrib
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
    rw [← this]
    refine Finset.sum_le_sum fun x _ => ?_
    have := abs_sub (bet x (x+n)-μ) (bet 0 X-μ)
    rwa [sub_sub_sub_cancel_right] at this
  have B' : X*|bet 0 X-μ| ≤ X*(4*Dl h)+(2^(h+2)+2) := by
    refine (mul_le_mul_of_nonneg_left B X0.le).trans (le_of_eq ?_)
    rw [mul_add,mul_div_cancel₀ _ X0.ne']
  have nc : ((2:ℝ)^k) = n := by rw [hn]; push_cast; rfl
  rw [nc]
  have t : (4:ℝ) ≤ 2^(h+2) := by
    have : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
    rw [pow_add]; linarith
  have e1 : (2+X*2^(h+3))/n+(2^(h+2)+2) ≤ 2^(h+4)/n*(X:ℝ) := by
    rw [div_add' _ _ _ (by linarith),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have a1 : (2:ℝ)^(h+3) = 2*2^(h+2) := by ring
    have a2 : (2:ℝ)^(h+4) = 4*2^(h+2) := by ring
    rw [a1,a2]
    have : (2^(h+2)+2)*(n:ℝ) ≤ (2^(h+2)+2)*X := mul_le_mul_of_nonneg_left nX (by positivity)
    nlinarith
  linarith

/-- first-conflict, Proposition 8, the first bound. -/
theorem eight_one (k : ℕ) : Wn k ≤ 8*Dl (k/2)+16*(2:ℝ)^(-(k:ℝ)/2) := by
  refine (eight_one' k).trans (add_le_add le_rfl ?_)
  rw [pow_add,show ((2:ℝ)^4) = 16 by norm_num,mul_comm _ (16:ℝ),mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : ((k/2:ℕ):ℝ) ≤ k/2 := Nat.cast_div_le
  linarith

/-! ### Second bound -/

lemma slide (g : ℕ → ℝ) (n a t : ℕ) :
    ∑ i ∈ Finset.range n, (g (a+t+i)-g (a+i)) = ∑ x ∈ Finset.Ico a (a+t), (g (x+n)-g x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,Finset.sum_Ico_succ_top (by omega),← ih]
    have := Finset.sum_range_sub (fun i => g (a+t+i)) n
    rw [Nat.add_zero] at this
    rw [← this,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a+t+1+i = a+t+(i+1) by omega]; ring

lemma block_mean (hv : Pc v) (h : ℕ) (μ : ℝ) (hn : 1 ≤ n) :
    L h v*|F h v-μ| ≤ ∑ x ∈ Finset.Ico (P^[h] v.1) (P^[h] v.2), |bet x (x+n)-μ|+n := by
  have l := (it_lt h).2 hv.lt
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le l.le
  have e := gg_block hv h μ
  have n0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s := slide (gg μ) n (P^[h] v.1) t
  rw [← ht] at s
  have near : ∀ i ∈ Finset.range n, |(gg μ (P^[h] v.2)-gg μ (P^[h] v.1))-
      (gg μ (P^[h] v.2+i)-gg μ (P^[h] v.1+i))| ≤ 2*i := fun i _ => by
    have q (a : ℕ) : |dd (a+i)-dd a| ≤ i := by
      rw [dd_seg (by omega)]
      refine (DZ.Ray.abs_dR _).trans (by rw [length_seg]; exact Nat.cast_le.2 (by omega))
    have q1 := q (P^[h] v.2)
    have q2 := q (P^[h] v.1)
    rw [show (gg μ (P^[h] v.2)-gg μ (P^[h] v.1))-(gg μ (P^[h] v.2+i)-gg μ (P^[h] v.1+i)) =
      (dd (P^[h] v.1+i)-dd (P^[h] v.1))-(dd (P^[h] v.2+i)-dd (P^[h] v.2)) by unfold gg; push_cast; ring]
    exact (abs_sub _ _).trans (by linarith)
  have tot := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum near)
  rw [Finset.sum_sub_distrib,s,Finset.sum_const,Finset.card_range,nsmul_eq_mul,e] at tot
  have gauss : ∑ i ∈ Finset.range n, 2*(i:ℝ) ≤ n*n := by
    have : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2*(i:ℝ) = m*m-m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
    rw [this]; linarith
  have w : ∑ x ∈ Finset.Ico (P^[h] v.1) (P^[h] v.2), (gg μ (x+n)-gg μ x) =
      n*∑ x ∈ Finset.Ico (P^[h] v.1) (P^[h] v.2), (bet x (x+n)-μ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => gg_bet hn x
  rw [w,← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n by linarith)] at tot
  have tot : |L h v*(F h v-μ)-∑ x ∈ Finset.Ico (P^[h] v.1) (P^[h] v.2), (bet x (x+n)-μ)| ≤ n :=
    le_of_mul_le_mul_left (tot.trans gauss) (by linarith)
  have b := Finset.abs_sum_le_sum_abs (fun x => bet x (x+n)-μ) (Finset.Ico (P^[h] v.1) (P^[h] v.2))
  have c := abs_sub_abs_le_abs_sub (L h v*(F h v-μ)) (∑ x ∈ Finset.Ico (P^[h] v.1) (P^[h] v.2), (bet x (x+n)-μ))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ L h v by linarith [L_pos hv h])] at c
  linarith

lemma root_pow (h : ℕ) : ((2^(h/4):ℕ):ℝ)*(3/4)^h ≤ (9/10)^h := by
  have a : ((2^(h/4):ℕ):ℝ)^4 ≤ 2^h := by
    push_cast; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow]
  calc _ ≤ (2:ℝ)^h*((3/4)^h)^4 := mul_le_mul_of_nonneg_right a (by positivity)
    _ = (2*(3/4)^4)^h := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ ((9/10)^4)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

/-- first-conflict, Proposition 8, the second bound. -/
theorem eight_two (h : ℕ) : Dl h ≤ Wn (h/4)+5*(9/10)^h := by
  classical
  refine ciSup_le fun j => ?_
  set n := 2^(h/4) with hn
  have n1 : 1 ≤ n := Nat.one_le_two_pow
  have p := A_pos (j+h)
  have A4 : (4/3)^h*A j ≤ A (j+h) := A_pow h j
  have e34 : (3/4:ℝ)^h*(4/3)^h = 1 := by rw [← mul_pow]; norm_num
  have t0 : (0:ℝ) < (3/4)^h := by positivity
  have Aj : A j ≤ (3/4)^h*A (j+h) := by
    calc A j = (3/4)^h*((4/3)^h*A j) := by rw [← mul_assoc,e34,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left A4 t0.le
  have inv : 1/A (j+h) ≤ (3/4)^h := by
    rw [div_le_iff₀ (by linarith)]; linarith [A_pos j]
  have np := root_pow h
  have nine : (3/4:ℝ)^h ≤ (9/10)^h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have nA : (n:ℝ) ≤ A (j+h) := by
    have l1 : (9/10:ℝ)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (n:ℝ)*(3/4)^h ≤ (3/4)^h*A (j+h) := by linarith [A_pos j]
    exact le_of_mul_le_mul_left (by linarith) t0
  have NA := A_eq (j+h)
  have Nn : 2^(h/4) ≤ N (j+h) := by
    have : (n:ℝ) ≤ N (j+h) := by linarith
    exact_mod_cast this
  have w := wm_Wn Nn
  have w2 := Wn_le_two (h/4)
  set μ := M (j+h) with hμ
  set X := N (j+h) with hX
  have X0 : (0:ℝ) < X := by linarith
  unfold wm at w
  rw [div_le_iff₀ X0,← hn] at w
  have B : |bet 0 X-μ| ≤ 2/X := by
    have f : μ*A (j+h) = dd X-dd 1 := by
      have := FL root_pc (j+h)
      change μ*A (j+h) = _ at this
      rw [this]; unfold D; rw [root,it_one]; rfl
    have e : bet 0 X-μ = (dd 1-μ)/X := by
      rw [NA] at f
      rw [bet_zero,eq_div_iff X0.ne',sub_mul,div_mul_cancel₀ _ X0.ne']; linarith
    rw [e,abs_div,abs_of_pos X0]
    refine div_le_div_of_nonneg_right ?_ X0.le
    have g1 := dd_abs 1
    have g2 := M_abs (j+h)
    rw [Nat.cast_one] at g1
    linarith [abs_sub (dd 1) μ]
  have C : ∑ x ∈ Finset.Ico 1 X, |bet x (x+n)-μ| ≤ Wn (h/4)*X+2 := by
    have a : ∑ x ∈ Finset.Ico 1 X, |bet x (x+n)-μ| ≤ ∑ x ∈ Finset.Ico 1 X, (|bet x (x+n)-bet 0 X|+2/X) :=
      Finset.sum_le_sum fun x _ => by
        have := abs_add_le (bet x (x+n)-bet 0 X) (bet 0 X-μ)
        rw [sub_add_sub_cancel] at this; linarith
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico] at a
    have b : ∑ x ∈ Finset.Ico 1 X, |bet x (x+n)-bet 0 X| ≤ ∑ x ∈ Finset.range X, |bet x (x+n)-bet 0 X| :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_range.2 (Finset.mem_Ico.1 hx).2)
        fun _ _ _ => abs_nonneg _
    have c : ((X-1:ℕ):ℝ)*(2/X) ≤ 2 := by
      have : ((X-1:ℕ):ℝ) ≤ X := Nat.cast_le.2 (by omega)
      calc _ ≤ (X:ℝ)*(2/X) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 := by field_simp
    linarith
  have S : ∑ v ∈ row j, L h v*|F h v-μ| ≤ ∑ x ∈ Finset.Ico 1 X, |bet x (x+n)-μ|+(row j).card*n := by
    refine (Finset.sum_le_sum fun v hv => block_mean (row_pc hv) h μ n1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    congr 1
    have T := desc_sum root_pc j (fun t => ∑ x ∈ Finset.range (P^[h] t), |bet x (x+n)-μ|)
    have a : P^[h] (P^[j] root.2) = X := it_add h j 2
    have b : P^[h] (P^[j] root.1) = 1 := by rw [it_add]; exact it_one _
    have X1 : 1 ≤ X := by omega
    rw [a,b,← Finset.sum_Ico_eq_sub _ X1] at T
    rw [← T]
    exact Finset.sum_congr rfl fun v hv => Finset.sum_Ico_eq_sub _ ((it_le h).2 (row_pc hv).lt.le)
  have cr : ((row j).card:ℝ) ≤ A j := by
    have := L_row j 0
    rw [Nat.add_zero] at this
    rw [← this,← nsmul_one,← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => L_pos (row_pc hv) 0
  unfold ev
  rw [div_le_iff₀ (by linarith)]
  have q1 : ((row j).card:ℝ)*n ≤ (9/10)^h*A (j+h) := by
    calc _ ≤ (3/4)^h*A (j+h)*n := mul_le_mul_of_nonneg_right (cr.trans Aj) (Nat.cast_nonneg _)
      _ = (n*(3/4)^h)*A (j+h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right np (by linarith)
  have q2 : (4:ℝ) ≤ 4*(9/10)^h*A (j+h) := by
    rw [div_le_iff₀ (by linarith)] at inv
    nlinarith
  have q3 : Wn (h/4)*X = Wn (h/4)*A (j+h)+Wn (h/4) := by rw [NA]; ring
  linarith

/-! ### The equivalences -/

lemma summable_div {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) {t : ℕ} (ht : 1 ≤ t) :
    Summable fun n => f (n/t) := by
  have e : ∀ n, ∑ i ∈ Finset.range (n*t), f (i/t) = t*∑ i ∈ Finset.range n, f i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => f n) fun i hi => by
        rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (Finset.mem_range.1 hi),Nat.add_zero]]
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine summable_of_sum_range_le (c := t*∑' i, f i) (fun n => h0 _) fun n => ?_
  calc _ ≤ ∑ i ∈ Finset.range (n*t), f (i/t) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_right n ht)) fun i _ _ => h0 _
    _ = _ := e n
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun i _ => h0 i) (Nat.cast_nonneg _)

lemma half_pow (k : ℕ) : (2:ℝ)^(-(k:ℝ)/2) = ((2:ℝ)^(-(1:ℝ)/2))^k := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; congr 1; ring

lemma half_lt : (2:ℝ)^(-(1:ℝ)/2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Σ Δ_h < ∞ if and only if Σ W(k) < ∞. -/
theorem eight_sum : Summable Dl ↔ Summable Wn := by
  constructor
  · intro h
    refine Summable.of_nonneg_of_le Wn_nonneg eight_one ?_
    refine ((summable_div Dl_nonneg h (by norm_num)).mul_left 8).add (Summable.mul_left 16 ?_)
    simp_rw [half_pow]
    exact summable_geometric_of_lt_one (by positivity) half_lt
  · intro h
    refine Summable.of_nonneg_of_le Dl_nonneg eight_two ?_
    exact (summable_div Wn_nonneg h (by norm_num)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5)

/-- Δ_h → 0 if and only if W(k) → 0. -/
theorem eight_lim : Tendsto Dl atTop (𝓝 0) ↔ Tendsto Wn atTop (𝓝 0) := by
  constructor
  · intro h
    refine squeeze_zero Wn_nonneg eight_one ?_
    have a := (h.comp (Nat.tendsto_div_const_atTop (show 2 ≠ 0 by norm_num))).const_mul 8
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2^(-(1:ℝ)/2) by positivity) half_lt).const_mul 16
    have := a.add b
    simp only [mul_zero,add_zero] at this
    simp only [half_pow]
    exact this
  · intro h
    refine squeeze_zero Dl_nonneg eight_two ?_
    have a := h.comp (Nat.tendsto_div_const_atTop (show 4 ≠ 0 by norm_num))
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 9/10 by norm_num) (by norm_num)).const_mul 5
    have := a.add b
    simp only [mul_zero,add_zero] at this
    exact this

end Kol.Tr
