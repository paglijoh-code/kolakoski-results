import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! structure/one-path, Section 4.1 and the step of Lemma 5: the independent-set polynomial with pair
weights in [0,1], at negative arguments. -/
namespace Kol.Op
open Finset
variable {E : Type*} [DecidableEq E] {w : Sym2 E → ℝ} {S T U J : Finset E} {i j n : E} {z y s : E → ℝ}

/-- The product of the weights of the pairs in J. -/
def pr (w : Sym2 E → ℝ) (J : Finset E) : ℝ := ∏ e ∈ J.sym2 with ¬ e.IsDiag, w e

/-- Q_S(z) = Σ_{J ⊆ S} (-1)^{|J|} Π_{i∈J} z_i Π_{{i,j}⊆J} w_{ij}. -/
def Q (w : Sym2 E → ℝ) (S : Finset E) (z : E → ℝ) : ℝ :=
  ∑ J ∈ S.powerset, (-1)^J.card*(∏ i ∈ J, z i)*pr w J

/-- The vector z·w_i. -/
def tw (w : Sym2 E → ℝ) (z : E → ℝ) (i : E) : E → ℝ := fun k => z k*w s(i,k)

lemma pr_empty : pr w ∅ = 1 := by simp [pr]
lemma Q_empty : Q w ∅ z = 1 := by simp [Q,pr_empty]

lemma pr_insert (h : i ∉ J) : pr w (insert i J) = (∏ k ∈ J, w s(i,k))*pr w J := by
  have e : (insert i J).sym2.filter (fun e => ¬ e.IsDiag) =
      J.image (fun k => s(i,k)) ∪ J.sym2.filter (fun e => ¬ e.IsDiag) := by
    ext e
    induction e with | _ a b =>
    simp only [mem_filter,Finset.mk_mem_sym2_iff,Finset.mem_insert,Sym2.mk_isDiag_iff,mem_union,mem_image,
      Sym2.eq_iff]
    constructor
    · rintro ⟨⟨rfl | a1,rfl | b1⟩,ne⟩
      · exact absurd rfl ne
      · exact Or.inl ⟨b,b1,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inl ⟨a,a1,Or.inr ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨⟨a1,b1⟩,ne⟩
    · rintro (⟨c,c1,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨⟨a1,b1⟩,ne⟩)
      · exact ⟨⟨Or.inl rfl,Or.inr c1⟩,fun e => h (e ▸ c1)⟩
      · exact ⟨⟨Or.inr c1,Or.inl rfl⟩,fun e => h (e ▸ c1)⟩
      · exact ⟨⟨Or.inr a1,Or.inr b1⟩,ne⟩
  unfold pr
  rw [e,prod_union,prod_image]
  · intro a _ b _ e
    rcases Sym2.eq_iff.1 e with e | e
    · exact e.2
    · exact e.2.trans e.1
  · refine Finset.disjoint_left.2 fun e a b => h ?_
    obtain ⟨c,-,rfl⟩ := mem_image.1 a
    exact (Finset.mk_mem_sym2_iff.1 (mem_filter.1 b).1).1

lemma pr_nonneg (hw : ∀ e, 0 ≤ w e) (J : Finset E) : 0 ≤ pr w J := prod_nonneg fun e _ => hw e

lemma Q_congr (h : ∀ k ∈ S, z k = y k) : Q w S z = Q w S y := by
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_congr rfl fun k hk => h k (mem_powerset.1 hJ hk)]

/-- (4.1). -/
theorem Q_insert (h : i ∉ S) (z : E → ℝ) : Q w (insert i S) z = Q w S z-z i*Q w S (tw w z i) := by
  unfold Q
  rw [sum_powerset_insert h,mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  have n : i ∉ J := fun c => h (mem_powerset.1 hJ c)
  rw [card_insert_of_notMem n,prod_insert n,pr_insert n]
  unfold tw
  rw [prod_mul_distrib,pow_succ]; ring

lemma Q_erase (h : i ∈ S) (z : E → ℝ) : Q w S z = Q w (S.erase i) z-z i*Q w (S.erase i) (tw w z i) := by
  have := Q_insert (w := w) (notMem_erase i S) z
  rwa [insert_erase h] at this

/-- z is good on S. -/
def Gd (w : Sym2 E → ℝ) (S : Finset E) (z : E → ℝ) : Prop := ∀ T ⊆ S, 0 < Q w T z

omit [DecidableEq E] in
lemma tw_nonneg (hw : ∀ e, 0 ≤ w e) (h : ∀ k, 0 ≤ z k) (i k : E) : 0 ≤ tw w z i k := mul_nonneg (h k) (hw _)
omit [DecidableEq E] in
lemma tw_le (hw : ∀ e, w e ≤ 1) (h : ∀ k, 0 ≤ z k) (i k : E) : tw w z i k ≤ z k :=
  mul_le_of_le_one_right (h k) (hw _)

/-- Lemma 4(a), the inequality. -/
theorem four_le (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) {S : Finset E} (g : Gd w S z) (y0 : ∀ k, 0 ≤ y k)
    (yz : ∀ k, y k ≤ z k) : Q w S z ≤ Q w S y := by
  induction c : S.card using Nat.strong_induction_on generalizing S y with | _ N ih =>
  have key : ∀ U ⊆ S, Q w S z ≤ Q w S (fun k => if k ∈ U then y k else z k) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert j U hj iu =>
      intro sub
      have hS : j ∈ S := sub (mem_insert_self j U)
      refine (iu fun k hk => sub (mem_insert_of_mem hk)).trans ?_
      set a : E → ℝ := fun k => if k ∈ U then y k else z k with ha
      set b : E → ℝ := fun k => if k ∈ insert j U then y k else z k with hb
      have ab : ∀ k ∈ S.erase j, a k = b k := by
        intro k hk
        have : k ≠ j := (mem_erase.1 hk).1
        simp [ha,hb,this]
      have aj : a j = z j := by simp [ha,hj]
      have bj : b j = y j := by simp [hb]
      have a0 : ∀ k, 0 ≤ a k := fun k => by
        simp only [ha]; split_ifs
        · exact y0 k
        · exact (y0 k).trans (yz k)
      have az : ∀ k, a k ≤ z k := fun k => by
        simp only [ha]; split_ifs
        · exact yz k
        · exact le_rfl
      rw [Q_erase hS a,Q_erase hS b,Q_congr ab,aj,bj,
        Q_congr (z := tw w a j) (y := tw w b j) fun k hk => by unfold tw; rw [ab k hk]]
      have small : (S.erase j).card < N := c ▸ card_erase_lt_of_mem hS
      have pos : 0 < Q w (S.erase j) (tw w a j) :=
        (g _ (erase_subset _ _)).trans_le (ih _ small (fun T hT => g T (hT.trans (erase_subset _ _)))
          (tw_nonneg w0 a0 j) (fun k => (tw_le w1 a0 j k).trans (az k)) rfl)
      rw [Q_congr (z := tw w a j) (y := tw w b j) fun k hk => by unfold tw; rw [ab k hk]] at pos
      have := mul_le_mul_of_nonneg_right (yz j) pos.le
      linarith
  refine (key S Subset.rfl).trans (Q_congr fun k hk => ?_).le
  simp [hk]

/-- Lemma 4(a). -/
theorem four_a (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (g : Gd w S z) (y0 : ∀ k, 0 ≤ y k)
    (yz : ∀ k, y k ≤ z k) : Gd w S y ∧ ∀ T ⊆ S, Q w T z ≤ Q w T y := by
  have a : ∀ T ⊆ S, Q w T z ≤ Q w T y := fun T hT =>
    four_le w0 w1 (fun V hV => g V (hV.trans hT)) y0 yz
  exact ⟨fun T hT => (g T hT).trans_le (a T hT),a⟩

lemma Gd.mono (h : T ⊆ S) (g : Gd w S z) : Gd w T z := fun V hV => g V (hV.trans h)

lemma Gd.congr (g : Gd w S z) (h : ∀ k ∈ S, z k = y k) : Gd w S y := fun V hV => by
  rw [← Q_congr fun k hk => h k (hV hk)]; exact g V hV

lemma Gd.insert_le (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (g : Gd w S z) (z0 : ∀ k, 0 ≤ z k)
    (hT : T ⊆ S) (h : i ∉ T) : Q w (insert i T) z ≤ Q w T z := by
  rw [Q_insert h]
  have := (four_a w0 w1 (g.mono hT) (tw_nonneg w0 z0 i) (tw_le w1 z0 i)).1 T Subset.rfl
  have := mul_nonneg (z0 i) this.le
  linarith

lemma Q_continuous {X : Type*} [TopologicalSpace X] {f : X → E → ℝ} (hf : Continuous f) (S : Finset E) :
    Continuous fun t => Q w S (f t) := by
  unfold Q
  have : ∀ i, Continuous fun t => f t i := fun i => (continuous_apply i).comp hf
  fun_prop

/-- Lemma 4(b). -/
theorem four_b (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) {f : unitInterval → E → ℝ} (hf : Continuous f)
    (f0 : ∀ t k, 0 ≤ f t k) (g : Gd w S (f 0)) (pos : ∀ t, 0 < Q w S (f t)) : Gd w S (f 1) := by
  have eq : {t | Gd w S (f t)} = {t | ∀ T ∈ S.powerset, ∀ i ∈ S \ T, Q w (insert i T) (f t) ≤ Q w T (f t)} := by
    ext t
    constructor
    · intro h T hT i hi
      exact h.insert_le w0 w1 (f0 t) (mem_powerset.1 hT) (mem_sdiff.1 hi).2
    · intro h T hT
      have key : ∀ V, V ⊆ S \ T → Q w (T ∪ V) (f t) ≤ Q w T (f t) := by
        intro V
        induction V using Finset.induction_on with
        | empty => intro _; simp
        | insert i V hi iv =>
          intro hV
          have a := hV (mem_insert_self i V)
          have b := iv fun k hk => hV (mem_insert_of_mem hk)
          have c : T ∪ V ⊆ S := union_subset hT fun k hk => (mem_sdiff.1 (hV (mem_insert_of_mem hk))).1
          rw [union_insert]
          refine (h _ (mem_powerset.2 c) i (mem_sdiff.2 ⟨(mem_sdiff.1 a).1,fun m => ?_⟩)).trans b
          rcases mem_union.1 m with m | m
          · exact (mem_sdiff.1 a).2 m
          · exact hi m
      have := key _ Subset.rfl
      rw [union_sdiff_of_subset hT] at this
      exact (pos t).trans_le this
  have cl : IsClosed {t | Gd w S (f t)} := by
    rw [eq]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun T => isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (Q_continuous hf _) (Q_continuous hf _)
  have op : IsOpen {t | Gd w S (f t)} := by
    have : {t | Gd w S (f t)} = ⋂ T ∈ S.powerset, {t | 0 < Q w T (f t)} := by
      ext t; simp [Gd]
    rw [this]
    exact isOpen_biInter_finset fun T _ => isOpen_lt continuous_const (Q_continuous hf _)
  have := IsClopen.eq_univ ⟨cl,op⟩ ⟨0,g⟩
  exact (this ▸ Set.mem_univ (1:unitInterval) : (1:unitInterval) ∈ {t | Gd w S (f t)})

/-! ### (4.4) -/

/-- The product of the weights from J to k. -/
def wj (w : Sym2 E → ℝ) (J : Finset E) (k : E) : ℝ := ∏ i ∈ J, w s(i,k)
/-- R_J in (4.4). -/
def RJ (w : Sym2 E → ℝ) (T : Finset E) (z : E → ℝ) (J : Finset E) : ℝ :=
  (∏ i ∈ J, z i)*pr w J*Q w (T \ J) (fun k => z k*wj w J k)

omit [DecidableEq E] in
lemma wj_nonneg (w0 : ∀ e, 0 ≤ w e) (J : Finset E) (k : E) : 0 ≤ wj w J k := prod_nonneg fun _ _ => w0 _
omit [DecidableEq E] in
lemma wj_le (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (J : Finset E) (k : E) : wj w J k ≤ 1 :=
  prod_le_one₀ (fun _ _ => w0 _) fun _ _ => w1 _

lemma RJ_nonneg (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (g : Gd w T z) (z0 : ∀ k, 0 ≤ z k)
    (J : Finset E) : 0 ≤ RJ w T z J := by
  refine mul_nonneg (mul_nonneg (prod_nonneg fun i _ => z0 i) (pr_nonneg w0 J)) ?_
  exact ((four_a w0 w1 g (fun k => mul_nonneg (z0 k) (wj_nonneg w0 J k))
    fun k => mul_le_of_le_one_right (z0 k) (wj_le w0 w1 J k)).1 _ sdiff_subset).le

lemma RJ_empty : RJ w T z ∅ = Q w T z := by simp [RJ,pr_empty,wj]

/-- (4.4). -/
theorem four_four (T : Finset E) (z s : E → ℝ) : Q w T (fun k => z k*(1+s k)) =
    ∑ J ∈ T.powerset, (-1)^J.card*RJ w T z J*∏ i ∈ J, s i := by
  induction T using Finset.induction_on generalizing z with
  | empty => simp [Q_empty,RJ_empty]
  | insert i T hi ih =>
    rw [Q_insert hi]
    have e : tw w (fun k => z k*(1+s k)) i = fun k => tw w z i k*(1+s k) := by
      funext k; unfold tw; ring
    rw [e,ih z,ih (tw w z i),sum_powerset_insert hi,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    have n : i ∉ J := fun c => hi (mem_powerset.1 hJ c)
    have a : RJ w (insert i T) z J = RJ w T z J-z i*RJ w T (tw w z i) J := by
      unfold RJ
      rw [insert_sdiff_of_notMem _ n,Q_insert fun c => hi (mem_sdiff.1 c).1]
      have e1 : tw w (fun k => z k*wj w J k) i = fun k => tw w z i k*wj w J k := by
        funext k; unfold tw; ring
      have e2 : ∏ k ∈ J, tw w z i k = (∏ k ∈ J, z k)*wj w J i := by
        unfold tw wj
        rw [prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun k _ => by rw [Sym2.eq_swap]
      rw [e1,e2]; ring
    have b : RJ w (insert i T) z (insert i J) = z i*RJ w T (tw w z i) J := by
      unfold RJ
      rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem fun c => hi (mem_sdiff.1 c).1,
        prod_insert n,pr_insert n]
      have e1 : (fun k => z k*wj w (insert i J) k) = fun k => tw w z i k*wj w J k := by
        funext k; unfold tw wj; rw [prod_insert n]; ring
      rw [e1]
      unfold tw
      rw [prod_mul_distrib]; ring
    rw [a,b,card_insert_of_notMem n,prod_insert n,pow_succ]; ring

/-! ### One step of Lemma 5 -/

/-- 1+t ≥ exp(t-t²) for |t| ≤ 1/16. -/
lemma exp_small {t : ℝ} (h : |t| ≤ 1/16) : Real.exp (t-t^2) ≤ 1+t := by
  rw [abs_le] at h
  have inv : Real.exp (t-t^2)*Real.exp (t^2-t) = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (t-t^2)
  have key : 1 ≤ (1+t)*Real.exp (t^2-t) := by
    rcases le_total 0 t with l | l
    · have a := Real.add_one_le_exp (t^2-t)
      have := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1+t)
      have : 0 ≤ t^3 := by positivity
      nlinarith
    · have a := Real.quadratic_le_exp_of_nonneg (x := t^2-t) (by nlinarith)
      have q : t^2 ≤ (t^2-t)^2 := by nlinarith [mul_nonneg (neg_nonneg.2 l) (sq_nonneg t),sq_nonneg (t^2)]
      have := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1+t)
      have : (1+t)*(1+(t^2-t)+t^2/2) ≤ (1+t)*(1+(t^2-t)+(t^2-t)^2/2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1+3*t)]
  have := mul_le_mul_of_nonneg_left key p.le
  nlinarith

/-- The step: if z is good on T ∪ {n} and z_n = 1/5, then z(1+s) is good on T for small s that do not
raise the linear part too much. -/
theorem step (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (hn : n ∉ T) (g : Gd w (insert n T) z)
    (z0 : ∀ k, 0 ≤ z k) (zn : z n = 1/5) (hs : ∀ k, |s k| ≤ (1-w s(n,k))/2)
    (lin : ∑ k ∈ T, RJ w T z {k}*s k ≤ 1/4*∑ k ∈ T, RJ w T z {k}*(1-w s(n,k))) :
    Gd w T (fun k => z k*(1+s k)) := by
  have gT : Gd w T z := g.mono (subset_insert n T)
  set v : E → ℝ := fun k => 1-w s(n,k) with hv
  have v0 : ∀ k, 0 ≤ v k := fun k => sub_nonneg.2 (w1 _)
  have v1 : ∀ k, v k ≤ 1 := fun k => sub_le_self _ (w0 _)
  have R0 := RJ_nonneg w0 w1 gT z0
  have split : ∀ f : Finset E → ℝ, ∑ J ∈ T.powerset, f J =
      f ∅+(∑ k ∈ T, f {k}+∑ J ∈ T.powerset with 2 ≤ J.card, f J) := by
    intro f
    have e : T.powerset = insert ∅ (T.image (fun k => ({k}:Finset E)) ∪ T.powerset.filter (2 ≤ ·.card)) := by
      ext J
      simp only [mem_powerset,Finset.mem_insert,mem_union,mem_image,mem_filter]
      constructor
      · intro h
        by_cases c : 2 ≤ J.card
        · exact Or.inr (Or.inr ⟨h,c⟩)
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : J.card ≤ 1) with c | c
          · exact Or.inl (card_eq_zero.1 c)
          · obtain ⟨k,rfl⟩ := card_eq_one.1 c
            exact Or.inr (Or.inl ⟨k,singleton_subset_iff.1 h,rfl⟩)
      · rintro (rfl | ⟨k,hk,rfl⟩ | h)
        · exact empty_subset _
        · exact singleton_subset_iff.2 hk
        · exact h.1
    conv_lhs => rw [e]
    rw [sum_insert,sum_union,sum_image fun a _ b _ h => singleton_injective h]
    · refine Finset.disjoint_left.2 fun J a b => ?_
      obtain ⟨k,-,rfl⟩ := mem_image.1 a
      have := (mem_filter.1 b).2
      rw [card_singleton] at this; omega
    · simp
  -- (4.5)
  have five : 1/4*(∑ k ∈ T, RJ w T z {k}*v k+∑ J ∈ T.powerset with 2 ≤ J.card, RJ w T z J*∏ i ∈ J, v i) <
      RJ w T z ∅ := by
    have a : 0 < Q w (insert n T) z := g _ Subset.rfl
    rw [Q_insert hn,zn] at a
    have b : tw w z n = fun k => z k*(1+(-v k)) := by
      funext k; simp only [tw,hv]; ring
    have c : Q w T (tw w z n) = ∑ J ∈ T.powerset, RJ w T z J*∏ i ∈ J, v i := by
      rw [b,four_four]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_neg]
      have : (-1:ℝ)^J.card*(-1)^J.card = 1 := by rw [← mul_pow]; norm_num
      linear_combination (RJ w T z J*∏ i ∈ J, v i)*this
    rw [c,split] at a
    simp only [prod_empty,prod_singleton,mul_one] at a
    rw [RJ_empty] at a ⊢
    linarith
  have pos : ∀ t : unitInterval, 0 < Q w T (fun k => z k*(1+t*s k)) := by
    intro t
    have t0 := t.2.1
    have t1 := t.2.2
    rw [four_four,split]
    simp only [card_empty,pow_zero,one_mul,prod_empty,mul_one,card_singleton,pow_one,prod_singleton]
    have l : -(1/4*∑ k ∈ T, RJ w T z {k}*v k) ≤ ∑ k ∈ T, -1*RJ w T z {k}*(t*s k) := by
      have e : ∑ k ∈ T, -1*RJ w T z {k}*(t*s k) = -(t*∑ k ∈ T, RJ w T z {k}*s k) := by
        rw [mul_sum,← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
      have p : 0 ≤ ∑ k ∈ T, RJ w T z {k}*v k := sum_nonneg fun k _ => mul_nonneg (R0 _) (v0 k)
      rw [e,neg_le_neg_iff]
      exact (mul_le_mul_of_nonneg_left lin t0).trans (mul_le_of_le_one_left (by positivity) t1)
    have m : -(1/4*∑ J ∈ T.powerset with 2 ≤ J.card, RJ w T z J*∏ i ∈ J, v i) ≤
        ∑ J ∈ T.powerset with 2 ≤ J.card, (-1)^J.card*RJ w T z J*∏ i ∈ J, (t*s i) := by
      rw [mul_sum,← sum_neg_distrib]
      refine sum_le_sum fun J hJ => ?_
      have c := (mem_filter.1 hJ).2
      have a : |∏ i ∈ J, ((t:ℝ)*s i)| ≤ 1/4*∏ i ∈ J, v i := by
        rw [abs_prod]
        calc ∏ i ∈ J, |(t:ℝ)*s i| ≤ ∏ i ∈ J, (1/2*v i) := by
              refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
              rw [abs_mul,abs_of_nonneg t0]
              have := mul_le_of_le_one_left (abs_nonneg (s i)) t1
              have := hs i
              simp only [hv]; linarith
          _ = (1/2)^J.card*∏ i ∈ J, v i := by rw [prod_mul_distrib,prod_const]
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => v0 i)
            calc (1/2:ℝ)^J.card ≤ (1/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) c
              _ = _ := by norm_num
      have b : |(-1)^J.card*RJ w T z J*∏ i ∈ J, ((t:ℝ)*s i)| ≤ 1/4*(RJ w T z J*∏ i ∈ J, v i) := by
        rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (R0 J)]
        have := mul_le_mul_of_nonneg_left a (R0 J)
        linarith
      exact (abs_le.1 b).1
    linarith
  have := four_b (S := T) w0 w1 (f := fun t k => z k*(1+t*s k)) (by fun_prop) (fun t k => by
    refine mul_nonneg (z0 k) ?_
    have := mul_le_of_le_one_left (abs_nonneg (s k)) t.2.2
    have a := (abs_le.1 (by rw [abs_mul,abs_of_nonneg t.2.1]; exact this : |(t:ℝ)*s k| ≤ |s k|)).1
    have := hs k
    have := v1 k
    simp only [hv] at this
    linarith) (by simpa using gT) pos
  simpa using this

/-- The choice of a child. With c = Σ R_k (1+v_k/4) u_k and cX ≤ 0, |X| ≤ 1, the vector
z_k(1+v_k/4)exp(u_kX-(v_k/16)²) is good. -/
theorem choice (w0 : ∀ e, 0 ≤ w e) (w1 : ∀ e, w e ≤ 1) (hn : n ∉ T) (g : Gd w (insert n T) z)
    (z0 : ∀ k, 0 ≤ z k) (zn : z n = 1/5) {u : E → ℝ} (hu : ∀ k, |u k| ≤ (1-w s(n,k))/16) {X : ℝ}
    (hX : |X| ≤ 1) (c : (∑ k ∈ T, RJ w T z {k}*((1+(1-w s(n,k))/4)*u k))*X ≤ 0) :
    Gd w T (fun k => z k*((1+(1-w s(n,k))/4)*Real.exp (u k*X-((1-w s(n,k))/16)^2))) := by
  have v0 : ∀ k, 0 ≤ 1-w s(n,k) := fun k => sub_nonneg.2 (w1 _)
  have v1 : ∀ k, 1-w s(n,k) ≤ 1 := fun k => sub_le_self _ (w0 _)
  have ux : ∀ k, |u k*X| ≤ (1-w s(n,k))/16 := fun k => by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hX).trans (hu k)
  have a := step (s := fun k => (1-w s(n,k))/4+(1+(1-w s(n,k))/4)*(u k*X)) w0 w1 hn g z0 zn (fun k => by
    have := abs_le.1 (ux k)
    have := v0 k
    have := v1 k
    generalize 1-w s(n,k) = v at *
    generalize u k*X = t at *
    rw [abs_le]; constructor <;> nlinarith) (by
    have e : ∑ k ∈ T, RJ w T z {k}*((1-w s(n,k))/4+(1+(1-w s(n,k))/4)*(u k*X)) =
        1/4*(∑ k ∈ T, RJ w T z {k}*(1-w s(n,k)))+(∑ k ∈ T, RJ w T z {k}*((1+(1-w s(n,k))/4)*u k))*X := by
      rw [mul_sum,sum_mul,← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e]; linarith)
  refine (four_a w0 w1 a (fun k => mul_nonneg (z0 k) (mul_nonneg (by linarith [v0 k])
    (Real.exp_pos _).le)) fun k => mul_le_mul_of_nonneg_left ?_ (z0 k)).1
  have b : Real.exp (u k*X-((1-w s(n,k))/16)^2) ≤ 1+u k*X := by
    have a := abs_le.1 (ux k)
    have := v1 k
    have q : (u k*X)^2 ≤ ((1-w s(n,k))/16)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ux k) 2
    generalize ((1-w s(n,k))/16)^2 = b at *
    generalize u k*X = t at *
    have h1 : |t| ≤ 1/16 := by rw [abs_le]; constructor <;> linarith
    exact (Real.exp_le_exp.2 (by linarith : t-b ≤ t-t^2)).trans (exp_small h1)
  have := mul_le_mul_of_nonneg_left b (by linarith [v0 k] : 0 ≤ 1+(1-w s(n,k))/4)
  linarith

end Kol.Op
