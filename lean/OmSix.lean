import OmFive
import OmLim

/-! structure/one-mean, Corollary 6 and (9.1): complementary tiles in the rows of K.

* `cm v`: the complement Cv.
* `pv j H v`: the probability that a uniform site of the row I_H lies in a tile of height j that is the word v.
* `om j H`, `om2 j H`: ω_j(H) and ω′_j(H). Words that do not occur contribute 0, so the sums run over
  the finite set of the words that occur. -/
namespace Kol.Om
open List hiding range
open Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm Filter Topology
open Kol.FS (Ex)
open Kol.Hist (Col)
variable {k n i j a m H : ℕ} {x y z : Ray} {c : Bool} {ε B δ t s : ℝ}

/-! ### Pairs in a list -/
lemma count_sum (S : Finset (List Bool)) (W : List (List Bool)) {f : List Bool → ℝ} (f0 : ∀ v, 0 ≤ f v) :
    ∑ v ∈ S, (W.count v:ℝ)*f v ≤ (W.map f).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    have e : ∀ v, ((a::W).count v:ℝ)*f v = (W.count v:ℝ)*f v+if a = v then f v else 0 := by
      intro v; rw [count_cons]
      by_cases h : a = v
      · rw [ite_eq_left (beq_iff_eq.2 h),ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right (by rwa [beq_iff_eq]),ite_eq_right h]; push_cast; ring
    rw [Finset.sum_congr rfl fun v _ => e v,Finset.sum_add_distrib,Finset.sum_ite_eq,map_cons,sum_cons]
    have := f0 a
    split_ifs <;> linarith

lemma pair_sum (S : Finset (List Bool)) (W : List (List Bool)) {f : List Bool → ℝ} (f0 : ∀ v, 0 ≤ f v)
    {g : List Bool → List Bool} (hg : Function.Injective g)
    {κ : ℝ} (h : ∀ v ∈ S, κ ≤ f v+f (g v)) :
    κ*∑ v ∈ S, min (W.count v:ℝ) (W.count (g v)) ≤ 2*(W.map f).sum := by
  have a := count_sum S W f0
  have b := count_sum (S.image g) W f0
  rw [Finset.sum_image fun _ _ _ _ e => hg e] at b
  have : κ*∑ v ∈ S, min (W.count v:ℝ) (W.count (g v)) ≤
      ∑ v ∈ S, ((W.count v:ℝ)*f v+(W.count (g v):ℝ)*f (g v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have m0 : 0 ≤ min (W.count v:ℝ) (W.count (g v)) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right (h v hv) m0
    have := mul_le_mul_of_nonneg_right (min_le_left (W.count v:ℝ) (W.count (g v))) (f0 v)
    have := mul_le_mul_of_nonneg_right (min_le_right (W.count v:ℝ) (W.count (g v))) (f0 (g v))
    linarith
  rw [Finset.sum_add_distrib] at this
  linarith

/-! ### Tiles as words -/

def cm (v : List Bool) : List Bool := v.map (!·)

lemma cm_inj : Function.Injective cm := map_injective_iff.2 fun a b h => by simpa using h

lemma be_cm (v : List Bool) : be (cm v) = -be v := by
  unfold be cm; rw [d_map_not,length_map]; push_cast; ring

lemma E_head {b b' : Bool} {u u' : List Bool} (h0 : u ≠ []) (h : E b u = E b' u') : b = b' := by
  cases u with
  | nil => exact absurd rfl h0
  | cons a u =>
    cases u' with
    | nil => cases a <;> simp [E] at h
    | cons a' u' =>
      have := congrArg head? h
      cases a <;> cases a' <;> simpa [E] using this

lemma E_same : ∀ (b : Bool) (u v : List Bool), E b u = E b v → u = v
  | _,[],[],_ => rfl
  | _,[],a::v,h => by cases a <;> simp [E,val] at h
  | _,a::u,[],h => by cases a <;> simp [E,val] at h
  | b,a::u,a'::v,h => by
    have key : ∀ (c : Bool) (u : List Bool), E c u = [] ∨ ∃ t, E c u = c::t := by
      intro c u; cases u with
      | nil => exact .inl rfl
      | cons z u => right; cases z <;> simp [E,val]
    cases a <;> cases a' <;> simp only [E,val,Bool.false_eq_true,ite_false,ite_true,
      List.replicate,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
    · rw [E_same _ u v h]
    · rcases key (!b) u with h1 | ⟨t,h1⟩ <;> rw [h1] at h <;> simp at h
    · rcases key (!b) v with h1 | ⟨t,h1⟩ <;> rw [h1] at h <;> simp at h
    · rw [E_same _ u v h]

/-- A word determines the letter it comes from. -/
lemma letter_eq {c c' : Bool} {y y' : Ray} : ∀ n, Ex n [c] y = Ex n [c'] y' → c = c' := by
  intro n
  induction n with
  | zero => intro h; exact (cons_eq_cons.1 h).1
  | succ n ih =>
    intro h
    rw [Ex_snoc,Ex_snoc] at h
    have b := E_head (length_pos_iff.1 (Ex_pos n c y)) h
    rw [b] at h
    exact ih (E_same _ _ _ h)

/-- The complement of a 2-tile is a 2-tile, with the last letter of the column changed. -/
lemma cm_ex (h : 1 ≤ j) (y : Ray) : ∃ y', cm (ex j y) = ex j y' := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n+1 := ⟨j-1,by omega⟩
  refine ⟨fun i => if i = n then !y n else y i,?_⟩
  change (Ex (n+1) [true] y).map (!·) = Ex (n+1) [true] _
  rw [Ex_snoc,Ex_snoc,← E_not_map]
  simp only [ite_true]
  congr 1
  exact Ex_congr _ _ fun i hi => by simp [(show i ≠ n by omega)]

lemma tw_form (k : ℕ) (w : List Bool) (y : Ray) : ∀ q ∈ tw k w y, ∃ z, q.1 = Ex k [q.2] z := by
  induction w generalizing y with
  | nil => intro q h; simp [tw] at h
  | cons c w ih =>
    intro q h
    rw [tw,mem_append] at h
    rcases h with h | h
    · rw [eq_of_mem_replicate h]; exact ⟨y,rfl⟩
    · exact ih _ q h

/-! ### ω and ω′ -/

/-- The words of the tiles of height j above the sites of I_H. -/
def wo (j H : ℕ) : List (List Bool) := (mt j (H-j) [true] (Col 2)).map Prod.fst

noncomputable def pv (j H : ℕ) (v : List Bool) : ℝ := ((wo j H).count v:ℝ)/((Tr.N (H+1):ℝ)-Tr.N H)
noncomputable def om (j H : ℕ) : ℝ := ∑ v ∈ (wo j H).toFinset, min (pv j H v) (pv j H (cm v))
open Classical in
noncomputable def om2 (j H : ℕ) : ℝ :=
  ∑ v ∈ (wo j H).toFinset with (∃ y, v = ex j y), min (pv j H v) (pv j H (cm v))

lemma row_len (H : ℕ) : ((ex H (Col 2)).length:ℝ) = (Tr.N (H+1):ℝ)-Tr.N H := by
  rw [row_ex,length_seg,Nat.cast_sub (N_le H)]

lemma row_pos (H : ℕ) : (0:ℝ) < (Tr.N (H+1):ℝ)-Tr.N H := by rw [← row_len]; exact ex_pos _ _

lemma wo_len (h : j ≤ H) : ((wo j H).length:ℝ) = (Tr.N (H+1):ℝ)-Tr.N H := by
  rw [← row_len,wo,length_map,mt_length,Nat.add_sub_cancel' h]

lemma sum_pv (S : Finset (List Bool)) (j H : ℕ) : ∑ v ∈ S, min (pv j H v) (pv j H (cm v)) =
    (∑ v ∈ S, min ((wo j H).count v:ℝ) ((wo j H).count (cm v)))/((Tr.N (H+1):ℝ)-Tr.N H) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => (min_div_div_right (row_pos H).le _ _)

lemma om_nonneg (j H : ℕ) : 0 ≤ om j H :=
  Finset.sum_nonneg fun _ _ => le_min (div_nonneg (Nat.cast_nonneg _) (row_pos H).le)
    (div_nonneg (Nat.cast_nonneg _) (row_pos H).le)

lemma om_le_one (h : j ≤ H) : om j H ≤ 1 := by
  rw [om,sum_pv,div_le_one (row_pos H),← wo_len h]
  have := pair_sum (wo j H).toFinset (wo j H) (f := fun _ => 1) (fun _ => zero_le_one) cm_inj (κ := 2)
    fun _ _ => by norm_num
  rw [map_const',sum_replicate,nsmul_eq_mul,mul_one] at this
  linarith

lemma far (b m : ℝ) : |m| ≤ |b-m| ∨ |m| ≤ |-b-m| := by
  by_contra h
  rw [not_or,not_le,not_le] at h
  have := abs_add_le (b-m) (-b-m)
  rw [show b-m+(-b-m) = -(2*m) by ring,abs_neg,abs_mul,abs_two] at this
  linarith

noncomputable def fa (m : ℝ) (v : List Bool) : ℝ := if |m| ≤ |be v-m| then 1 else 0
lemma fa_nonneg (m : ℝ) (v : List Bool) : 0 ≤ fa m v := by unfold fa; split_ifs <;> norm_num
lemma fa_pair (m : ℝ) (v : List Bool) : 1 ≤ fa m v+fa m (cm v) := by
  have a := fa_nonneg m v
  have b := fa_nonneg m (cm v)
  rcases far (be v) m with h | h
  · have : fa m v = 1 := ite_eq_left h
    linarith
  · have : fa m (cm v) = 1 := ite_eq_left (by rwa [be_cm])
    linarith
lemma fa_sum (m : ℝ) (L : List (List Bool)) : (L.map (fa m)).sum = (L.countP fun v => decide (|m| ≤ |be v-m|) : ℕ) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [map_cons,sum_cons,ih,countP_cons,fa]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · exact absurd (decide_eq_true h1) h2
    · exact absurd (of_decide_eq_true h2) h1
    · push_cast; ring

/-- The first inequality of §8.3. -/
theorem om_le (j H : ℕ) : om j H ≤ 2*Pr j H (Col 2) |mr H| := by
  have := pair_sum (wo j H).toFinset (wo j H) (fa_nonneg (mr H)) cm_inj (κ := 1) fun v _ => fa_pair _ v
  rw [one_mul,fa_sum,wo,countP_map] at this
  rw [om,sum_pv,Pr,row_len,mul_div_assoc']
  exact div_le_div_of_nonneg_right this (row_pos H).le

/-- The same for ω′. -/
theorem om2_le (h : 1 ≤ j) (H : ℕ) : om2 j H ≤ 2*Pr2 j H (Col 2) |mr H| := by
  classical
  set M := mt j (H-j) [true] (Col 2) with hM
  set W := (M.filter fun q => q.2).map Prod.fst with hW
  have two : ∀ y, (wo j H).count (ex j y) = W.count (ex j y) := by
    intro y
    rw [wo,hW,count_eq_countP,count_eq_countP,countP_map,countP_map,countP_filter]
    refine countP_congr fun q hq => ?_
    obtain ⟨z,hz⟩ := tw_form _ _ _ q hq
    simp only [Function.comp,beq_iff_eq,Bool.and_eq_true]
    refine ⟨fun e => ⟨e,?_⟩,fun e => e.1⟩
    exact letter_eq j (hz.symm.trans e)
  have p := pair_sum ((wo j H).toFinset.filter fun v => ∃ y, v = ex j y) W (fa_nonneg (mr H)) cm_inj (κ := 1)
    fun v _ => fa_pair _ v
  have e : ∑ v ∈ (wo j H).toFinset with (∃ y, v = ex j y), min (W.count v:ℝ) (W.count (cm v)) =
      ∑ v ∈ (wo j H).toFinset with (∃ y, v = ex j y), min ((wo j H).count v:ℝ) ((wo j H).count (cm v)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨y,rfl⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨y',e⟩ := cm_ex h y
    rw [e,two,two]
  rw [one_mul,e,fa_sum,hW,countP_map,countP_filter] at p
  rw [om2,sum_pv,Pr2,row_len,mul_div_assoc']
  exact div_le_div_of_nonneg_right p (row_pos H).le

/-! ### Corollary 6 -/

/-- **Corollary 6(a)**, the bound. -/
theorem six_a_bound {A : ℝ} (h : ∀ᶠ m : ℕ in atTop, m*ee m ≤ A) :
    ∃ k0, ∀ j ≥ k0, ∀ H ≥ j, om j H ≤ 6*Real.exp (-(5e-7*mr H^2*j/(1+A^2))) := by
  obtain ⟨k0,h⟩ := five_a h
  refine ⟨k0,fun j hj H hH => ?_⟩
  by_cases m0 : mr H = 0
  · rw [m0]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,zero_div,neg_zero,Real.exp_zero]
    linarith [om_le_one hH]
  · have := h j hj H hH (Col 2) |mr H| (abs_pos.2 m0) (by linarith [mr_abs H])
    rw [sq_abs] at this
    linarith [om_le j H]

lemma SS_of {A : ℝ} (h : ∀ᶠ m : ℕ in atTop, m*ee m ≤ A) : SS := by
  refine prop_one_a (α := 1) (A := A) (by norm_num) ?_
  filter_upwards [h,eventually_ge_atTop 1] with m hm m1
  have : (0:ℝ) < m := by exact_mod_cast m1
  rw [Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ this]; linarith

lemma Lit.SS (h : Lit) : SS := SS_of (A := 1) ((h.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le)

lemma mr_sq {f : ℕ → ℝ} (h : ∀ᶠ H in atTop, mr H^2 ≤ f H) (hf : Tendsto f atTop (𝓝 0)) : Tendsto mr atTop (𝓝 0) := by
  have a : Tendsto (fun H => mr H^2) atTop (𝓝 0) := squeeze_zero' (.of_forall fun _ => sq_nonneg _) h hf
  have b := a.sqrt
  rw [Real.sqrt_zero] at b
  simp only [Real.sqrt_sq_eq_abs] at b
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 b

/-- **Corollary 6(a)**, density 1/2 of the 2s. The note reads log(1/0) as ∞; here ω > 0 is a hypothesis. -/
theorem six_a {A : ℝ} (h : ∀ᶠ m : ℕ in atTop, m*ee m ≤ A) {J : ℕ → ℕ} (hJ : ∀ᶠ H in atTop, J H ≤ H)
    (hJ' : Tendsto J atTop atTop) (h0 : ∀ᶠ H in atTop, 0 < om (J H) H)
    (ho : Tendsto (fun H => Real.log (1/om (J H) H)/J H) atTop (𝓝 0)) : Tendsto DB.q atTop (𝓝 (1/2)) := by
  refine ((two_c (SS_of h)).out 1 2).2 ?_
  obtain ⟨k0,b⟩ := six_a_bound h
  have r : Tendsto (fun H => (J H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hJ'
  have l : Tendsto (fun H => (1+A^2)/5e-7*(Real.log 6/J H+Real.log (1/om (J H) H)/J H)) atTop (𝓝 0) := by
    have := ((r.const_div_atTop (Real.log 6)).add ho).const_mul ((1+A^2)/5e-7)
    rwa [add_zero,mul_zero] at this
  refine mr_sq ?_ l
  filter_upwards [hJ,h0,hJ'.eventually_ge_atTop (k0+1)] with H h1 h2 h3
  have j0 : (0:ℝ) < J H := by exact_mod_cast (by omega : 0 < J H)
  have := Real.log_le_log h2 (b (J H) (by omega) H h1)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at this
  rw [one_div,Real.log_inv,← add_div,mul_div_assoc',le_div_iff₀ j0]
  have p : 0 < 1+A^2 := by positivity
  have e : mr H^2*J H = (1+A^2)/5e-7*(5e-7*mr H^2*J H/(1+A^2)) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma Pr2_anti (k H : ℕ) (y : Ray) (h : s ≤ t) : Pr2 k H y t ≤ Pr2 k H y s := by
  unfold Pr2
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (countP_mono_left fun q _ hq => ?_)) (Nat.cast_nonneg _)
  rw [Bool.and_eq_true,decide_eq_true_iff] at hq ⊢
  exact ⟨h.trans hq.1,hq.2⟩

/-- **Corollary 6(b)**. -/
theorem six_b (h : Lit) {C : ℝ} {J : ℕ → ℕ} (hJ : ∀ᶠ H in atTop, J H ≤ H) (hJ' : Tendsto J atTop atTop)
    (ho : ∀ᶠ H in atTop, Real.exp (-(C*J H)) ≤ om2 (J H) H) : Tendsto DB.q atTop (𝓝 (1/2)) := by
  refine ((two_c h.SS).out 1 2).2 ?_
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (tendsto_order.2 ⟨fun b hb => .of_forall fun H => hb.trans_le (abs_nonneg _),fun t t0 => ?_⟩)
  filter_upwards [hJ,ho,hJ'.eventually_ge_atTop 1,hJ'.eventually (five_c h t0 (C+1))] with H h1 h2 h3 h4
  by_contra no
  change ¬|mr H| < t at no
  rw [not_lt] at no
  have a := om2_le h3 H
  have b := (Pr2_anti (J H) H (Col 2) no).trans (h4 H h1 (Col 2))
  have j0 : (1:ℝ) ≤ J H := by exact_mod_cast h3
  have e : Real.exp (-((C+1)*J H)) = Real.exp (-(C*J H))*Real.exp (-(J H:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have f : 2*Real.exp (-(J H:ℝ)) < 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    linarith [Real.exp_le_exp.2 j0,Real.exp_one_gt_d9]
  rw [e] at b
  have := mul_lt_mul_of_pos_left f (Real.exp_pos (-(C*J H)))
  linarith

/-! ### (9.1) -/

/-- **(9.1)**, the first inequality. -/
theorem nine_one_a (j H : ℕ) : mr H^2*om j H ≤ mq j H (Col 2) := by
  have := pair_sum (wo j H).toFinset (wo j H) (f := fun v => (be v-mr H)^2) (fun _ => sq_nonneg _) cm_inj
    (κ := 2*mr H^2) fun v _ => by
      rw [be_cm]; nlinarith [sq_nonneg (be v)]
  rw [om,sum_pv,mq,row_len,← mt_be,mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (row_pos H).le
  rw [wo,List.map_map] at this
  rw [List.map_map]
  change _ ≤ 2*(List.map (fun q : List Bool × Bool => (be q.1-mr H)^2) _).sum at this
  change _ ≤ (List.map (fun q : List Bool × Bool => (be q.1-mr H)^2) _).sum
  unfold wo; linarith

/-- **(9.1)**. -/
theorem nine_one (hS : SS) (h8 : 8 ≤ j) (h : j ≤ H) :
    mr H^2*om j H ≤ mq j H (Col 2) ∧ mq j H (Col 2) ≤ De j := ⟨nine_one_a j H,theorem_one' hS h8 h _⟩

/-- The density statement after (9.1). -/
theorem nine_density (hS : SS) {κ : ℝ} (k0 : 0 < κ) {J : ℕ → ℕ} (hJ : ∀ᶠ H in atTop, J H ≤ H)
    (hJ' : Tendsto J atTop atTop) (ho : ∀ᶠ H in atTop, κ ≤ om (J H) H) : Tendsto DB.q atTop (𝓝 (1/2)) := by
  refine ((two_c hS).out 1 2).2 ?_
  have l : Tendsto (fun H => De (J H)/κ) atTop (𝓝 0) := by
    have := (De_lim.comp hJ').div_const κ
    rwa [zero_div] at this
  refine mr_sq ?_ l
  filter_upwards [hJ,ho,hJ'.eventually_ge_atTop 8] with H h1 h2 h3
  obtain ⟨a,b⟩ := nine_one hS h3 h1
  rw [le_div_iff₀ k0]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (a.trans b)

end Kol.Om
