import CxFour
import KolakoskiCore.TileEmbed

/-! complexity-exponent, Theorem 3 and Corollary 5: what follows if K omits a smooth word. -/
namespace Kol.CX
open List Filter Topology
variable {a b c g i j m n h k L N : ℕ} {e : Bool} {p q u v w x y z : List Bool} {s : ℝ}

/-- N(p) = Y(1p) = Y(2p). -/
def NN (p : List Bool) : ℕ := Y (true :: p)

lemma NN_eq (e : Bool) (p : List Bool) : Y (e :: p) = NN p := by rw [NN,Y_cons,Y_cons]

lemma NN_bounds (p : List Bool) : 4/3*(Y p : ℝ) ≤ NN p ∧ (NN p : ℝ) ≤ 5/3*Y p := by
  have h := Y_step true p
  have h1 : (4 : ℝ)*Y p ≤ 3*NN p := by exact_mod_cast h.1
  have h2 : (3 : ℝ)*NN p ≤ 5*Y p := by exact_mod_cast h.2
  constructor <;> linarith

lemma NN_pos (p : List Bool) : (0 : ℝ) < NN p := Y_pos _

/-- E X_k^{−D} for a fair record of depth k. -/
noncomputable def EX (k : ℕ) : ℝ :=
  (∑ p ∈ layer Set.univ k, ((Y p : ℝ)/(4*(3/2)^k))^(-DD))/2^k

/-- (1.1). -/
theorem EX_eq (k : ℕ) : EX k = 4^DD*Wt Set.univ k DD := by
  have t (p : List Bool) : ((Y p : ℝ)/(4*(3/2)^k))^(-DD) = 4^DD*2^k*(Y p : ℝ)^(-DD) := by
    have hq : (((3 : ℝ)/2)^k)^DD = 2^k := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
        q_DD,Real.rpow_natCast]
    rw [Real.div_rpow (Y_pos p).le (by positivity),Real.rpow_neg (by positivity) DD,
      Real.rpow_neg (by positivity) DD,Real.mul_rpow (by norm_num) (by positivity),hq]
    field_simp
  rw [EX,Finset.sum_congr rfl fun p _ => t p,← Finset.mul_sum]
  unfold Wt
  field_simp

/-- Lemma 6.1, one generation. -/
lemma two_children (p : List Bool) :
    (NN p : ℝ)^(-DD) ≤ (NN (true :: p) : ℝ)^(-DD)+(NN (false :: p) : ℝ)^(-DD) := by
  have h := convex_sum (Finset.univ : Finset Bool) ⟨true,Finset.mem_univ _⟩
    (fun e => (NN (e :: p) : ℝ)) (fun e _ => NN_pos _) DD_pos.le
  have sum : (NN (true :: p) : ℝ)+NN (false :: p) = 3*NN p := by
    have := Y_pair true true p
    have e1 : NN (true :: p) = Y (true :: true :: p) := rfl
    have e2 : NN (false :: p) = Y (true :: false :: p) := rfl
    have e3 : NN p = Y (true :: p) := rfl
    exact_mod_cast (by omega : NN (true :: p)+NN (false :: p) = 3*NN p)
  simp only [Fintype.sum_bool,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat] at h
  rw [sum] at h
  have P := NN_pos p
  have t : (2 : ℝ)^(-DD-1)*(NN p : ℝ)^(-DD) = (3*(NN p : ℝ))^(-DD) := by
    rw [show (3*(NN p : ℝ)) = 3/2*(2*NN p) by ring,Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) P.le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),q_DD,
      Real.rpow_sub_one (by norm_num)]
    ring
  rw [← t] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- The sum over the children h generations later. -/
lemma below_succ (f : List Bool → ℝ) (v : List Bool) (h : ℕ) :
    ∑ p ∈ below Set.univ v (h+1), f p =
      ∑ p ∈ below Set.univ v h, (f (true :: p)+f (false :: p)) := by
  classical
  have inj (c : Bool) : Function.Injective fun v : List Bool => c :: v :=
    fun _ _ h => (cons_eq_cons.1 h).2
  have eq : below Set.univ v (h+1) = (below Set.univ v h).image (fun v => true :: v) ∪
      (below Set.univ v h).image fun v => false :: v := by
    ext p
    simp only [Finset.mem_union,Finset.mem_image,mem_below,Set.mem_univ,true_and]
    constructor
    · rintro ⟨b,l,rfl⟩
      cases b with
      | nil => simp at l
      | cons e b =>
        have l' : b.length = h := by simpa using l
        cases e
        · exact Or.inr ⟨_,⟨b,l',rfl⟩,rfl⟩
        · exact Or.inl ⟨_,⟨b,l',rfl⟩,rfl⟩
    · rintro (⟨q,⟨b,rfl,rfl⟩,rfl⟩ | ⟨q,⟨b,rfl,rfl⟩,rfl⟩) <;> exact ⟨_ :: b,rfl,rfl⟩
  rw [eq,Finset.sum_union,Finset.sum_image fun _ _ _ _ h => inj true h,
    Finset.sum_image fun _ _ _ _ h => inj false h,Finset.sum_add_distrib]
  rw [Finset.disjoint_left]
  intro u h1 h2
  obtain ⟨v,-,rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨w,-,h⟩ := Finset.mem_image.1 h2
  simp at h

/-- Lemma 6.1 for the full tree of h generations. -/
theorem lemma_six_one (v : List Bool) (h : ℕ) :
    (NN v : ℝ)^(-DD) ≤ ∑ p ∈ below Set.univ v h, (NN p : ℝ)^(-DD) := by
  induction h with
  | zero =>
    have : below Set.univ v 0 = {v} := by
      ext p; rw [mem_below,Finset.mem_singleton]
      constructor
      · rintro ⟨-,b,l,rfl⟩; rw [length_eq_zero_iff.1 l]; rfl
      · rintro rfl; exact ⟨trivial,[],rfl,rfl⟩
    rw [this,Finset.sum_singleton]
  | succ h ih =>
    rw [below_succ]
    exact ih.trans (Finset.sum_le_sum fun p _ => two_children p)

/-- The stopped descendants of p. -/
noncomputable def under (n : ℕ) (p : List Bool) : Finset (List Bool) :=
  @Finset.filter _ (fun z => p <:+ z) (Classical.decPred _) (stops Set.univ n)

lemma mem_under : z ∈ under n p ↔ Stop n z ∧ p <:+ z := by
  unfold under
  refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans ?_
  rw [mem_stops]; simp

/-- Lemma 6.1 for the tree of the stopped records. -/
theorem leaves (n : ℕ) : ∀ (N : ℕ) (p : List Bool), n+4-Y p ≤ N → Y p < n+4 →
    (NN p : ℝ)^(-DD) ≤ ∑ z ∈ under n p, (NN z : ℝ)^(-DD) := by
  classical
  intro N
  induction N with
  | zero => intro p h1 h2; omega
  | succ N ih =>
    intro p h1 h2
    have step (e : Bool) : (NN (e :: p) : ℝ)^(-DD) ≤ ∑ z ∈ under n (e :: p), (NN z : ℝ)^(-DD) := by
      have := Y_lt e p
      by_cases q : Y (e :: p) < n+4
      · exact ih _ (by omega) q
      · refine Finset.single_le_sum (f := fun z => (NN z : ℝ)^(-DD))
          (fun z _ => (Real.rpow_pos_of_pos (NN_pos z) _).le)
          (mem_under.2 ⟨⟨not_lt.1 q,fun b v r hb => ?_⟩,suffix_refl _⟩)
        cases b with
        | nil => exact absurd rfl hb
        | cons c b =>
          rw [cons_append,cons_eq_cons] at r
          have := Y_mono b v
          rw [← r.2] at this; omega
    have dis : Disjoint (under n (true :: p)) (under n (false :: p)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      have a := (mem_under.1 h1).2
      have b := (mem_under.1 h2).2
      have := suffix_of_suffix_length_le a b (by simp)
      have := this.eq_of_length (by simp)
      simp at this
    refine (two_children p).trans ((add_le_add (step true) (step false)).trans ?_)
    rw [← Finset.sum_union dis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
      fun z _ _ => (Real.rpow_pos_of_pos (NN_pos z) _).le
    rcases Finset.mem_union.1 hz with h | h <;> obtain ⟨h1,h2⟩ := mem_under.1 h
    · exact mem_under.2 ⟨h1,(suffix_cons _ _).trans h2⟩
    · exact mem_under.2 ⟨h1,(suffix_cons _ _).trans h2⟩

/-- Lemma 6.2, the first part. -/
theorem lemma_six_two (hk : 4*(5/3 : ℝ)^k < n+4) :
    (((n : ℝ)+4)/5)^DD*EX k ≤ (stops Set.univ n).card := by
  classical
  have low : ∀ p ∈ layer Set.univ k, Y p < n+4 := fun p hp => by
    have := (Y_pow p).2
    rw [(mem_layer.1 hp).1] at this
    exact_mod_cast this.trans_lt hk
  have a : ∑ p ∈ layer Set.univ k, (NN p : ℝ)^(-DD) ≤
      ∑ z ∈ stops Set.univ n, (NN z : ℝ)^(-DD) := by
    refine (Finset.sum_le_sum fun p hp => leaves n _ p le_rfl (low p hp)).trans ?_
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        fun z _ _ => (Real.rpow_pos_of_pos (NN_pos z) _).le
      obtain ⟨p,-,h⟩ := Finset.mem_biUnion.1 hz
      exact mem_stops.2 ⟨trivial,(mem_under.1 h).1⟩
    · intro p hp q hq ne
      rw [Function.onFun,Finset.disjoint_left]
      intro z h1 h2
      have lp := (mem_layer.1 hp).1
      have lq := (mem_layer.1 hq).1
      exact ne ((suffix_of_suffix_length_le (mem_under.1 h1).2 (mem_under.1 h2).2
        (by rw [lp,lq])).eq_of_length (by rw [lp,lq]))
  have n4 : (0 : ℝ) < n+4 := by positivity
  have b : ∑ z ∈ stops Set.univ n, (NN z : ℝ)^(-DD) ≤
      (stops Set.univ n).card*(4/3*((n : ℝ)+4))^(-DD) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    have h1 : ((n : ℝ)+4) ≤ Y z := by exact_mod_cast (mem_stops.1 hz).2.1
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [(NN_bounds z).1])
      (neg_nonpos.2 DD_pos.le)
  have c : (5/3 : ℝ)^(-DD)*Wt Set.univ k DD ≤ ∑ p ∈ layer Set.univ k, (NN p : ℝ)^(-DD) := by
    unfold Wt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Real.mul_rpow (by norm_num) (Y_pos p).le]
    exact Real.rpow_le_rpow_of_nonpos (NN_pos p) (NN_bounds p).2 (neg_nonpos.2 DD_pos.le)
  have t := c.trans (a.trans b)
  rw [Real.rpow_neg (by positivity),Real.rpow_neg (by positivity)] at t
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at t
  refine le_trans (le_of_eq ?_) t
  rw [EX_eq,show (4/3*((n : ℝ)+4)) = 5/3*(4*(((n : ℝ)+4)/5)) by ring,
    Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by norm_num) (by positivity)]
  field_simp

lemma stops_mono : Monotone fun n => (stops Set.univ n).card :=
  monotone_nat_of_le_succ fun n => by
    change (stops Set.univ n).card ≤ (stops Set.univ (n+1)).card
    rw [stops_step]; omega

lemma ps_mono : Monotone ps := monotone_nat_of_le_succ fun n => by
  rw [(first_difference n).2]; omega

/-- Lemma 6.2, the second part. -/
theorem lemma_six_two_words (hk : 4*(5/3 : ℝ)^k < n+4) :
    n*((((n : ℝ)+4)/5)^DD*EX k) ≤ ps (2*n) := by
  have grow (m : ℕ) : m*(stops Set.univ n).card ≤ ps (n+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc,(first_difference (n+m)).2,add_mul,one_mul]
      exact add_le_add ih (stops_mono (Nat.le_add_right n m))
  have := grow n
  rw [← two_mul] at this
  exact (mul_le_mul_of_nonneg_left (lemma_six_two hk) (Nat.cast_nonneg n)).trans
    (by exact_mod_cast this)

/-- Both letters occur in M(p), p ≠ ε. -/
lemma both (c : Bool) (h : p ≠ []) : c ∈ Mk p := by
  cases p with
  | nil => exact absurd rfl h
  | cons e p =>
    rw [Mk,Pd_eq]
    cases hw : Mk p with
    | nil => cases c <;> cases e <;> simp [E]
    | cons y u =>
      obtain ⟨r,hr⟩ := DZ.Cy.E_cons_head (e ^^ (y :: u).length.bodd) y u
      rw [hr]
      generalize (e ^^ (y :: u).length.bodd) = d
      cases c <;> cases d <;> simp

/-- A tile word occurs below every record. -/
lemma tile_below (c : Bool) (hp : p ≠ []) (ts : List Bool) :
    ∃ b, b.length = ts.length ∧ W c ts <:+: Mk (b ++ p) := by
  induction ts using reverseRecOn with
  | nil =>
    obtain ⟨x,y,e⟩ := append_of_mem (both c hp)
    exact ⟨[],rfl,x,y,by rw [nil_append,e]; simp [W,Wf]⟩
  | append_singleton ts g ih =>
    obtain ⟨b,l,x,y,e⟩ := ih
    let d := (g ^^ x.length.bodd) ^^ (Mk (b ++ p)).length.bodd
    refine ⟨d :: b,by simp [l],?_⟩
    have hd : (d ^^ (Mk (b ++ p)).length.bodd) = (g ^^ x.length.bodd) := by
      simp only [d]; cases g <;> cases x.length.bodd <;> cases (Mk (b ++ p)).length.bodd <;> rfl
    rw [cons_append,Mk,Pd_eq,hd,W,Wf_snoc,← W]
    refine IsInfix.trans ?_ ((prefix_append _ _).isInfix.trans (suffix_cons _ _).isInfix)
    rw [← e,E_append,E_append,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact ⟨_,_,rfl⟩

/-- Lemma 6.3. -/
theorem lemma_six_three (hw : DB.Smooth w) (ho : w ∉ LK) :
    ∃ h, 1 ≤ h ∧ ∀ p ∈ RK, p ≠ [] → ∃ b, b.length = h ∧ b ++ p ∉ RK := by
  obtain ⟨c,ts,A,B,e,-,-⟩ := OM.tile_embedding w hw 0
  have main : ∀ p ∈ RK, p ≠ [] → ∃ b, b.length = ts.length ∧ b ++ p ∉ RK := by
    intro p _ hp
    obtain ⟨b,l,i⟩ := tile_below c hp ts
    refine ⟨b,l,fun ⟨a,o⟩ => ho ?_⟩
    obtain ⟨a',h⟩ := o.infix (IsInfix.trans ⟨A,B,e.symm⟩ i)
    exact ⟨a',h⟩
  refine ⟨ts.length,?_,main⟩
  by_contra h
  obtain ⟨p,hp,l⟩ := RK_all 1
  obtain ⟨b,lb,hb⟩ := main p hp (by rintro rfl; simp at l)
  rw [length_eq_zero_iff.1 (by omega : b.length = 0)] at hb
  exact hb hp

/-- The part of the moment carried by the records outside K. -/
noncomputable def out (k : ℕ) : ℝ :=
  ∑ p ∈ layer Set.univ k, @ite _ (p ∈ RK) (Classical.dec _) 0 ((NN p : ℝ)^(-DD))

lemma out_le (k : ℕ) : out k ≤ Wt Set.univ k DD := by
  classical
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact (term_pos p DD).le
  · exact Real.rpow_le_rpow_of_nonpos (Y_pos p) (by linarith [(NN_bounds p).1,Y_pos p])
      (neg_nonpos.2 DD_pos.le)

lemma out_nonneg (k : ℕ) : 0 ≤ out k := by
  classical
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact le_rfl
  · exact (Real.rpow_pos_of_pos (NN_pos p) _).le

/-- (6.2) in recursive form: the mass outside gains a fixed share of the mass inside. -/
theorem out_step {f : List Bool → ℝ} (h : ℕ) (hf : ∀ v ∈ RK, v.length = k →
      f v ≤ ∑ p ∈ below Set.univ v h, @ite _ (p ∈ RK) (Classical.dec _) 0 ((NN p : ℝ)^(-DD))) :
    out k+∑ v ∈ layer RK k, f v ≤ out (h+k) := by
  classical
  have e : ∑ v ∈ layer RK k, f v = ∑ v ∈ layer Set.univ k, if v ∈ RK then f v else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp [mem_layer]
  rw [e,out,out,sort dict_all,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  by_cases q : v ∈ RK
  · rw [ite_eq_left q,ite_eq_left q,zero_add]; exact hf v q (mem_layer.1 hv).1
  · rw [ite_eq_right q,ite_eq_right q,add_zero]
    refine (lemma_six_one v h).trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨-,b,-,rfl⟩ := mem_below.1 hp
    rw [ite_eq_right fun r => q (dict_RK.tail b v r)]

/-- Theorem 3(ii), the moment. -/
theorem moment_linear (hw : DB.Smooth w) (ho : w ∉ LK) (hd : DD ≤ dK) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*k ≤ EX k := by
  classical
  obtain ⟨h,h1,hh⟩ := lemma_six_three hw ho
  have l0 : 0 ≤ lm RK DD := by
    have := (lm_slope dict_RK DD_pos.le hd).1
    have t : lm RK dK = 0 := (ex_spec dict_RK).2
    have : 0 ≤ (dK-DD)*Real.log (4/3) :=
      mul_nonneg (sub_nonneg.2 hd) (Real.log_nonneg (by norm_num))
    linarith
  have Z (j : ℕ) (hj : j ≠ 0) : (72 : ℝ)^(-DD) ≤ Wt RK j DD := by
    have a := Wt_exp dict_RK DD_pos.le hj
    have : (1 : ℝ) ≤ Real.exp (j*lm RK DD) := Real.one_le_exp (by positivity)
    rw [Real.rpow_neg (by norm_num),inv_le_iff_one_le_mul₀' (by positivity)]
    exact this.trans a
  set r : ℝ := ((5/3 : ℝ)^(h+1))^(-DD)
  have r0 : 0 < r := by positivity
  have mono (k : ℕ) : out k ≤ out (k+1) := by
    have := out_step (k := k) (f := fun _ => 0) 1 fun v _ _ => Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact le_rfl
      · exact (Real.rpow_pos_of_pos (NN_pos p) _).le
    rw [Finset.sum_const_zero,add_zero,add_comm 1 k] at this; exact this
  have gain (k : ℕ) (hk : k ≠ 0) : out k+r*(72 : ℝ)^(-DD) ≤ out (h+k) := by
    refine le_trans (add_le_add_right ?_ _) (out_step (k := k) (f := fun v => r*(Y v : ℝ)^(-DD)) h
      fun v hv l => ?_)
    · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Z k hk) r0.le
    · obtain ⟨b,lb,hb⟩ := hh v hv (by rintro rfl; exact hk l.symm)
      refine le_trans ?_ (Finset.single_le_sum (fun p _ => ?_)
        (mem_below.2 ⟨trivial,b,lb,rfl⟩ : b ++ v ∈ below Set.univ v h))
      · rw [ite_eq_right hb,← Real.mul_rpow (by positivity) (Y_pos v).le]
        refine Real.rpow_le_rpow_of_nonpos (NN_pos _) ?_ (neg_nonpos.2 DD_pos.le)
        have a := (NN_bounds (b ++ v)).2
        have b' := (Y_append b v).2
        rw [lb] at b'
        rw [pow_succ]; linarith
      · split_ifs
        · exact le_rfl
        · exact (Real.rpow_pos_of_pos (NN_pos p) _).le
  set g := r*(72 : ℝ)^(-DD)
  have g0 : 0 < g := by positivity
  have many (j : ℕ) : j*g ≤ out (h*j+1) := by
    induction j with
    | zero => simpa using out_nonneg 1
    | succ j ih =>
      have := gain (h*j+1) (by omega)
      rw [show h+(h*j+1) = h*(j+1)+1 by ring] at this
      push_cast; linarith
  have hR : (0 : ℝ) < h := by exact_mod_cast h1
  refine ⟨4^DD*(g/(4*h)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*h+2)] with k hk
  have a := many ((k-1)/h)
  have b := monotone_nat_of_le_succ mono (show h*((k-1)/h)+1 ≤ k by
    have := Nat.mul_div_le (k-1) h; omega)
  have c := out_le k
  have d : (k : ℝ)/(4*h) ≤ ((k-1)/h : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := k-1) (b := h) (by omega)
    have : k ≤ (k-1)/h*(4*h) := by
      have : 2 ≤ (k-1)/h := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have := Nat.mul_le_mul_right h this
      have e : (k-1)/h*(4*h) = 4*((k-1)/h*h) := by ring
      omega
    exact_mod_cast this
  rw [EX_eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_right d g0.le
  calc g/(4*h)*k = k/(4*h)*g := by ring
    _ ≤ _ := this.trans (a.trans (b.trans c))

/-- The number of smooth words and the moment at a depth of order log n. -/
theorem words_moment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
    Real.log N/2 ≤ k ∧ (N : ℝ)^(1+DD)*EX k ≤ C*ps N := by
  refine ⟨3*15^DD,by positivity,?_⟩
  have big : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_ge_atTop (2*(Real.log 12+1)),eventually_ge_atTop 12] with N h1 h2
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set n := N/2
  have n3 : (N : ℝ)/3 ≤ n := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : N ≤ n*3)
  have q0 : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  have q1 : Real.log (5/3) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5/3 by norm_num); linarith
  have n4 : (1 : ℝ) ≤ n/4 := by
    have : (12 : ℝ) ≤ N := by exact_mod_cast h2
    linarith
  have l1 : Real.log N-Real.log 12 ≤ Real.log (n/4) := by
    rw [← Real.log_div N0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have l0 : 0 ≤ Real.log ((n : ℝ)/4) := Real.log_nonneg n4
  set k := ⌊Real.log (n/4)/Real.log (5/3)⌋₊
  have k1 : Real.log (n/4)/Real.log (5/3) < k+1 := Nat.lt_floor_add_one _
  have k2 : (k : ℝ) ≤ Real.log (n/4)/Real.log (5/3) := Nat.floor_le (by positivity)
  have k3 : Real.log (n/4) ≤ Real.log (n/4)/Real.log (5/3) := le_div_self l0 q0 q1
  refine ⟨k,by linarith,?_⟩
  have pw : (5/3 : ℝ)^k ≤ n/4 := by
    rw [← Real.log_le_log_iff (by positivity) (by linarith),Real.log_pow]
    exact (le_div_iff₀ q0).1 k2
  have a := lemma_six_two_words (n := n) (k := k) (by linarith)
  have b : (ps (2*n) : ℝ) ≤ ps N := by exact_mod_cast ps_mono (by omega : 2*n ≤ N)
  have E0 : 0 ≤ EX k := by rw [EX_eq]; exact mul_nonneg (by positivity) (Wt_pos dict_all k DD).le
  have c : ((N : ℝ)/15)^DD ≤ (((n : ℝ)+4)/5)^DD :=
    Real.rpow_le_rpow (by positivity) (by linarith) DD_pos.le
  have d : (N : ℝ)/3*(((N : ℝ)/15)^DD*EX k) ≤ ps N :=
    le_trans (mul_le_mul n3 (mul_le_mul_of_nonneg_right c E0) (by positivity) (Nat.cast_nonneg n))
      (a.trans b)
  rw [Real.div_rpow N0.le (by norm_num)] at d
  rw [Real.rpow_add N0,Real.rpow_one]
  calc (N : ℝ)*(N : ℝ)^DD*EX k = 3*15^DD*((N : ℝ)/3*((N : ℝ)^DD/15^DD*EX k)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left d (by positivity)

/-- The moment bound gives the bound for the number of words. -/
theorem words_log (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*k ≤ EX k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*((n : ℝ)^(1+DD)*Real.log n) ≤ ps n := by
  obtain ⟨c,c0,hc⟩ := h
  obtain ⟨C,C0,hC⟩ := words_moment
  obtain ⟨K,hK⟩ := eventually_atTop.1 hc
  have big : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c/(2*C),by positivity,?_⟩
  filter_upwards [hC,big.eventually_ge_atTop (2*(K : ℝ))] with n ⟨k,h1,h2⟩ h3
  have k0 : K ≤ k := by exact_mod_cast (by linarith : (K : ℝ) ≤ k)
  have P : (0 : ℝ) ≤ (n : ℝ)^(1+DD) := by positivity
  have h4 : c*(Real.log n/2) ≤ EX k := (mul_le_mul_of_nonneg_left h1 c0.le).trans (hK k k0)
  have h5 := (mul_le_mul_of_nonneg_left h4 P).trans h2
  calc _ = (n : ℝ)^(1+DD)*(c*(Real.log n/2))/C := by field_simp
    _ ≤ _ := (div_le_iff₀ C0).2 (by linarith)

/-- Theorem 3. -/
theorem theorem_three (hw : DB.Smooth w) (ho : w ∉ LK) :
    (dK < DD ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (pc n : ℝ) ≤ (n : ℝ)^(1+DD-ε)) ∨
    (DD ≤ dK ∧ ∃ c : ℝ, 0 < c ∧ (∀ᶠ k : ℕ in atTop, c*k ≤ EX k) ∧
      ∀ᶠ n : ℕ in atTop, c*((n : ℝ)^(1+DD)*Real.log n) ≤ ps n) := by
  rcases lt_or_ge dK DD with h | h
  · refine Or.inl ⟨h,(DD-dK)/3,by linarith,?_⟩
    obtain ⟨C,-,hC⟩ := upper (s := dK+(DD-dK)/3) (by linarith)
    have big : Tendsto (fun n : ℕ => (n : ℝ)^((DD-dK)/3)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    filter_upwards [big.eventually_ge_atTop C,eventually_ge_atTop 1] with n h1 h2
    have n0 : (0 : ℝ) < n := by exact_mod_cast h2
    refine (hC n h2).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
    rw [← Real.rpow_add n0]
    exact le_of_eq (by congr 1; ring)
  · obtain ⟨c,c0,hc⟩ := moment_linear hw ho h
    obtain ⟨c',c0',hc'⟩ := words_log ⟨c,c0,hc⟩
    refine Or.inr ⟨h,min c c',lt_min c0 c0',?_,?_⟩
    · filter_upwards [hc] with k hk
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k)).trans hk
    · filter_upwards [hc'] with n hn
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))).trans hn

/-- If d > D the moment grows exponentially, whether or not K omits a word. -/
theorem moment_exp (h : DD < dA) : 0 < lm Set.univ DD ∧
    ∀ k : ℕ, k ≠ 0 → (18 : ℝ)^(-DD)*Real.exp (k*lm Set.univ DD) ≤ EX k := by
  constructor
  · have := (lm_slope dict_all DD_pos.le h.le).1
    have t : lm Set.univ dA = 0 := (ex_spec dict_all).2
    have : 0 < (dA-DD)*Real.log (4/3) := mul_pos (sub_pos.2 h) (Real.log_pos (by norm_num))
    linarith
  · intro k hk
    have a := Wt_exp dict_all DD_pos.le hk
    rw [EX_eq,Real.rpow_neg (by norm_num),inv_mul_le_iff₀ (by positivity),← mul_assoc,
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num at a ⊢; exact a

/-- The remark after Theorem 3: (1.2) holds anyway for d > D, and in case (ii) with d = D also
d_K = D. -/
theorem remark_three : (DD < dA → ∃ c : ℝ, 0 < c ∧ (∀ᶠ k : ℕ in atTop, c*k ≤ EX k) ∧
      ∀ᶠ n : ℕ in atTop, c*((n : ℝ)^(1+DD)*Real.log n) ≤ ps n) ∧
    (DD ≤ dK → dA = DD → dK = DD) := by
  refine ⟨fun h => ?_,fun h1 h2 => le_antisymm (dK_bounds.2.trans_eq h2) h1⟩
  obtain ⟨l,hl⟩ := moment_exp h
  have a : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*k ≤ EX k := by
    refine ⟨18^(-DD)*lm Set.univ DD,by positivity,?_⟩
    filter_upwards [eventually_ne_atTop 0] with k hk
    refine le_trans ?_ (hl k hk)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.add_one_le_exp (k*lm Set.univ DD); linarith
  obtain ⟨c,c0,hc⟩ := a
  obtain ⟨c',c0',hc'⟩ := words_log ⟨c,c0,hc⟩
  refine ⟨min c c',lt_min c0 c0',?_,?_⟩
  · filter_upwards [hc] with k hk
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k)).trans hk
  · filter_upwards [hc'] with n hn
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))).trans hn

lemma LK_LS : LK ⊆ LS := fun w ⟨a,h⟩ => by
  have : DB.Smooth (seg a (a+w.length)) := DB.smooth_seg _ _
  rw [Occ] at h; rwa [h] at this

/-- If K contains every smooth word, then d_K = d. -/
theorem all_words (h : LS ⊆ LK) : dK = dA := by
  have e : LK = LS := Set.Subset.antisymm LK_LS h
  have a := theorem_one LP_sub (Set.Subset.refl LK)
  rw [e] at a
  have := tendsto_nhds_unique a smooth_exponent
  linarith

/-- liminf E X_k^{−D}/k = 0. -/
def Small : Prop := ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, EX k ≤ ε*k

/-- The second hypothesis of Corollary 5 implies the first. -/
theorem small_of_words (h : ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n : ℕ in atTop, (ps n : ℝ) ≤ ε*((n : ℝ)^(1+DD)*Real.log n)) : Small := by
  intro ε e0
  obtain ⟨C,C0,hC⟩ := words_moment
  have big : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine frequently_atTop.2 fun K => ?_
  obtain ⟨n,h1,⟨k,h2,h3⟩,h4,h5⟩ := ((h (ε/(2*C)) (by positivity)).and_eventually
    (hC.and ((big.eventually_ge_atTop (2*(K : ℝ))).and (eventually_ge_atTop 1)))).exists
  have n0 : (0 : ℝ) < n := by exact_mod_cast h5
  refine ⟨k,by exact_mod_cast (by linarith : (K : ℝ) ≤ k),?_⟩
  have P : (0 : ℝ) < (n : ℝ)^(1+DD) := by positivity
  have h6 := h3.trans (mul_le_mul_of_nonneg_left h1 C0.le)
  have h7 : C*(ε/(2*C)*((n : ℝ)^(1+DD)*Real.log n)) = (n : ℝ)^(1+DD)*(ε*(Real.log n/2)) := by
    field_simp
  rw [h7] at h6
  exact (le_of_mul_le_mul_left h6 P).trans (mul_le_mul_of_nonneg_left h2 e0.le)

/-- A linear lower bound for the moment contradicts the hypothesis. -/
lemma Small.not_linear (h : Small) : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c*k ≤ EX k := by
  rintro ⟨c,c0,hc⟩
  obtain ⟨k,h1,h2,h3⟩ := ((h (c/2) (by positivity)).and_eventually
    (hc.and (eventually_ge_atTop 1))).exists
  have : (1 : ℝ) ≤ k := by exact_mod_cast h3
  nlinarith

/-- Corollary 5. -/
theorem corollary_five (h : Small) : dA = DD ∧ ((∀ w, DB.Smooth w → ∃ a, seg a (a+w.length) = w) ↔
    Tendsto (fun n : ℕ => Real.log (pc n)/Real.log n) atTop (𝓝 (1+DD))) := by
  have d : dA = DD := by
    refine le_antisymm (not_lt.1 fun q => ?_) DD_le
    obtain ⟨c,c0,hc,-⟩ := remark_three.1 q
    exact h.not_linear ⟨c,c0,hc⟩
  have lim := theorem_one LP_sub (Set.Subset.refl LK)
  refine ⟨d,fun a => ?_,fun a => ?_⟩
  · have := all_words a
    rw [← d,← this]; exact lim
  · have e : dK = DD := by have := tendsto_nhds_unique lim a; linarith
    by_contra q
    push Not at q
    obtain ⟨w,hw,ho⟩ := q
    exact h.not_linear (moment_linear hw (fun ⟨a,o⟩ => ho a o) e.ge)

end Kol.CX
#print axioms Kol.CX.theorem_three
#print axioms Kol.CX.remark_three
#print axioms Kol.CX.small_of_words
#print axioms Kol.CX.corollary_five
