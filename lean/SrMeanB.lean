import SrNear
import SrLate

/-! short-returns, Theorem 2: near returns in mean form and in word form. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool}

/-- The sum over the return words of the place i in the row U, at most G places long, of F. -/
noncomputable def rs' (F : List Bool → ℝ) (G : ℕ) (U : List Bool) (i : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 G, if i+l < U.length ∧ U[i+l]? = U[i]? then F ((U.drop i).take l) else 0

/-- The mean of `rs'` for the law R_n: the tile type T has the probability χ(U)/3^{n+1}, U = W_n(T),
and the place i has the probability U_i/χ(U). -/
noncomputable def SM (F : List Bool → ℝ) (n G : ℕ) : ℝ :=
  ∑ T ∈ KS n, ∑ i ∈ Finset.range (Wty T).length, val ((Wty T).getD i false)/3^(n+1)*rs' F G (Wty T) i

/-- R_n is a probability. -/
theorem SM_total (n : ℕ) : ∑ T ∈ KS n, ∑ i ∈ Finset.range (Wty T).length,
    (val ((Wty T).getD i false):ℝ)/3^(n+1) = 1 := by
  have a (U : List Bool) : ∑ i ∈ Finset.range U.length, (val (U.getD i false):ℝ) = valsum U := by
    induction U with
    | nil => simp [valsum]
    | cons b U ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero,ih,valsum,List.map_cons,List.sum_cons]
      push_cast; ring
  have b (T : List Bool) (h : T ∈ KS n) (c : Bool) : Lty (T++[c]) = valsum (Wty T) := by
    cases T with
    | nil => simp [mem_KS] at h
    | cons s t => rw [Lty,List.cons_append,Wty,W,Wf_snoc,length_E]; rfl
  have t : ∑ T ∈ KS (n+1), (Lty T:ℝ)/(2*3^(n+1)) = 1 := by
    have h := tile_law (n+1) (fun _ => 1)
    simp only [mul_one,integral_const,probReal_univ,smul_eq_mul] at h
    exact h.symm
  rw [sum_KS_succ] at t
  rw [← t]
  refine Finset.sum_congr rfl fun T h => ?_
  rw [← Finset.sum_div,a,b T h,b T h]
  field_simp; ring

/-- The return sum of a row is read off its n-cell. -/
lemma fs_eq (n G : ℕ) (hx : x ∈ Xs) :
    fs n G x = rs' (fixn val n) G (Wty (kz n x)) (-tl n x).toNat := by
  have p := tl_nonpos_th_pos n hx
  have w := wd_tile n hx
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -tl n x by omega)
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ th n x-tl n x by omega)
  rw [hm,Int.toNat_natCast,show tl n x = -(i:ℤ) by omega] at w
  rw [← w,hi,Int.toNat_natCast,fs,rs',length_wd]
  refine Finset.sum_congr rfl fun l _ => ?_
  have g (j : ℕ) (h : j < m) : (wd x (-(i:ℤ)) m)[j]? = some (x (-(i:ℤ)+j)) := by
    rw [List.getElem?_eq_getElem (by rw [length_wd]; exact h)]; simp [wd]
  have c : ((l:ℤ) < th n x ∧ x l = x 0) ↔
      (i+l < m ∧ (wd x (-(i:ℤ)) m)[i+l]? = (wd x (-(i:ℤ)) m)[i]?) := by
    constructor
    · rintro ⟨a,b⟩
      have h : i+l < m := by omega
      refine ⟨h,?_⟩
      rw [g _ h,g i (by omega)]
      push_cast
      rw [show -(i:ℤ)+(i+l) = l by ring,show -(i:ℤ)+i = 0 by ring,b]
    · rintro ⟨h,b⟩
      rw [g _ h,g i (by omega)] at b
      push_cast at b
      rw [show -(i:ℤ)+(i+l) = l by ring,show -(i:ℤ)+i = 0 by ring] at b
      exact ⟨by omega,Option.some.inj b⟩
  by_cases h : (l:ℤ) < th n x ∧ x l = x 0
  swap
  · rw [ite_eq_right h,ite_eq_right (mt c.2 h)]
  rw [ite_eq_left h,ite_eq_left (c.1 h)]
  congr 1
  have h1 := (c.1 h).1
  have e : wd x (-(i:ℤ)) m = wd x (-(i:ℤ)) i++(wd x 0 l++wd x l (m-i-l)) := by
    have e1 := wd_add x (-(i:ℤ)) i (l+(m-i-l))
    have e2 := wd_add x 0 l (m-i-l)
    rw [show i+(l+(m-i-l)) = m by omega,show -(i:ℤ)+i = 0 by ring] at e1
    rw [zero_add] at e2
    rw [e1,e2]
  rw [e,List.drop_left' (length_wd _ _ _),List.take_left' (length_wd _ _ _)]

/-- The mean of the row under Dekking's law against the law R_n. -/
lemma fs_mean (n G : ℕ) : ∫ y, fs n G y ∂nu ≤ 3/2*SM (fixn val n) n G := by
  classical
  have r0 (U : List Bool) (i : ℕ) : 0 ≤ rs' (fixn val n) G U i :=
    Finset.sum_nonneg fun l _ => by split_ifs; exacts [(fixn_bounds _ _).1,le_rfl]
  have e : ∀ᵐ y ∂nu, fs n G y = ∑ T ∈ KS n, ∑ i ∈ Finset.range (Wty T).length,
      (Of n T i).indicator (fun _ => rs' (fixn val n) G (Wty T) i) y := by
    filter_upwards [ae_Xs nu_mem] with y hy
    have p := tl_nonpos_th_pos n hy
    have l := ln_int n hy
    have hi : (-tl n y).toNat < (Wty (kz n y)).length := by
      change _ < Lty (kz n y); omega
    rw [fs_eq n G hy,Finset.sum_eq_single (kz n y),Finset.sum_eq_single (-tl n y).toNat]
    · rw [Set.indicator_of_mem]
      exact ⟨rfl,show tl n y = -((-tl n y).toNat:ℤ) by omega⟩
    · intro j _ hj
      refine Set.indicator_of_notMem (fun h => hj ?_) _
      have : tl n y = -(j:ℤ) := h.2
      omega
    · exact fun h => absurd (Finset.mem_range.2 hi) h
    · intro T _ hT
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (s := Of n T j) (fun h => hT h.1.symm) _
    · exact fun h => absurd (kz_mem_KS n y) h
  rw [integral_congr_ae e,integral_finsetSum _ fun T _ => integrable_finsetSum _ fun i _ =>
    (integrable_const _).indicator (measurableSet_Of n T i),SM,Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (measurableSet_Of n T i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [integral_indicator_const _ (measurableSet_Of n T i),offset_mass n hT (Finset.mem_range.1 hi),
    smul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (r0 _ _)
  have v : (1:ℝ) ≤ val ((Wty T).getD i false) := by exact_mod_cast val_pos _
  rw [pow_succ,show (3:ℝ)/2*(val ((Wty T).getD i false)/(3^n*3)) =
    val ((Wty T).getD i false)*(1/(2*3^n)) by field_simp]
  exact le_mul_of_one_le_left (by positivity) v

/-- δ of Section 6. -/
noncomputable def dl : ℝ := gam-Real.log (3/2)
lemma dl_nonneg : 0 ≤ dl := sub_nonneg.2 gam_ge

/-- **Claim 3**: the n-cell of site 0 is not longer than e^{(gam+η)n}, with probability tending to 1. -/
theorem claim_three {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => nu.real {x | Real.exp ((gam+η)*n) < Lty (kz n x)}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (far_zero hη)
  filter_upwards [eventually_gt_atTop 0] with n n0
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs nu_mem] with x hx h
  have h' : Real.exp ((gam+η)*n) < Lty (kz n x) := h
  rw [← ln_eq n hx] at h'
  have := (Real.lt_log_iff_exp_lt (ln_pos n hx)).2 h'
  show η ≤ |Real.log (ln n x)/n-gam|
  refine le_trans ?_ (le_abs_self _)
  rw [le_sub_iff_add_le,le_div_iff₀ n0']; linarith

/-- **(6.4)**, the last form: a near copy with a probability ≥ c gives a large mean of fix_n. -/
theorem mean_core (G : ℕ → ℕ) {c η : ℝ} (hc : 0 < c) (hη : dl < η) :
    ∀ᶠ n : ℕ in atTop, c ≤ nu.real {x | Near n (G n) x} → Real.exp (-η*n) ≤ SM (fixn val n) n (G n) := by
  set e := (η-dl)/2 with he
  have e0 : 0 < e := by linarith
  have big : ∀ᶠ n : ℕ in atTop, 3/c ≤ Real.exp (e*n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop e0)).eventually_ge_atTop _
  filter_upwards [(claim_three e0).eventually_lt_const (half_pos hc),big] with n a b h
  set Λ := Real.exp ((gam+e)*n)
  have s : nu.real {x | Near n (G n) x} ≤ nu.real {x | Near n (G n) x ∧ (Lty (kz n x):ℝ) ≤ Λ}+
      nu.real {x | Λ < Lty (kz n x)} := by
    refine (measureReal_mono (fun x k => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rcases le_or_gt (Lty (kz n x):ℝ) Λ with q | q
    · exact Or.inl ⟨k,q⟩
    · exact Or.inr q
  have q := six_four n (G n) (Λ := Λ) (Real.exp_pos _).le
  have m := fs_mean n (G n)
  have lam : Λ*(2/3)^n = Real.exp ((dl+e)*n) := by
    have : ((2:ℝ)/3)^n = Real.exp (-Real.log (3/2)*n) := by
      rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
    rw [this,← Real.exp_add]; congr 1; unfold dl; ring
  rw [lam] at q
  have q2 := mul_le_mul_of_nonneg_left m (Real.exp_pos ((dl+e)*n)).le
  have k : c/2 ≤ Real.exp ((dl+e)*n)*(3/2*SM (fixn val n) n (G n)) := by linarith
  have u : 1 ≤ Real.exp (e*n)*(c/3) := by
    have := mul_le_mul_of_nonneg_right b (show 0 ≤ c/3 by positivity)
    rwa [show 3/c*(c/3) = 1 by field_simp] at this
  have v : Real.exp (η*n) = Real.exp ((dl+e)*n)*Real.exp (e*n) := by
    rw [← Real.exp_add]; congr 1; rw [he]; ring
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),v]
  have := mul_le_mul_of_nonneg_left k (Real.exp_pos (e*n)).le
  nlinarith

/-- Steps 1 and 2 of the proof of Theorem 2. -/
theorem near_bound {n r G : ℕ} (hr : r ≤ n) (hG : 2^r ≤ G) : (1-UU n r)/2 ≤ nu.real {x | Near n G x} := by
  have a := right_half n (n+r)
  have b : nu.real {x | ∃ z, 0 < z ∧ Cp n (n+r) z x} ≤ nu.real {x | Near n G x} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx h
    obtain ⟨z,z0,c⟩ := h
    exact near_of hr hG hx z0 c
  have c : nu.real {x | Once n (n+r) x}ᶜ ≤ nu.real {x | ∃ z, z ≠ 0 ∧ Cp n (n+r) z x} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs nu_mem] with x hx h
    exact copy_ex (by omega) hx h
  rw [probReal_compl_eq_one_sub (meas_once n (n+r))] at c
  unfold UU; linarith

/-- **Theorem 2(b)**. -/
theorem theorem_two_b (h : bal = 0) {γ η : ℝ} (hγ : 0 < γ) (hη : dl < η) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-η*n) ≤ SM (fixn val n) n ⌊Real.exp (γ*n)⌋₊ := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  set θ := min 1 (γ/(2*Real.log 2)) with hθ
  have t0 : 0 < θ := lt_min one_pos (by positivity)
  have t1 : θ ≤ 1 := min_le_left _ _
  have t2 : θ*Real.log 2 ≤ γ/2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (γ/(2*Real.log 2))) l.le
    rw [show γ/(2*Real.log 2)*Real.log 2 = γ/2 by field_simp] at this
    exact this
  have big : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp (γ/2*n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hγ))).eventually_ge_atTop _
  filter_upwards [mean_core (fun n : ℕ => ⌊Real.exp (γ*n)⌋₊) (show (0:ℝ) < 1/4 by norm_num) hη,
    (corollary_U_b h t0).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),big] with n a b c
  refine a (le_trans (by linarith) (near_bound (r := ⌈θ*n⌉₊) ?_ ?_))
  · exact Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) t1)
  · refine Nat.le_floor ?_
    push_cast
    have r := (Nat.ceil_lt_add_one (show 0 ≤ θ*n by positivity)).le
    calc (2:ℝ)^⌈θ*n⌉₊ = Real.exp (Real.log 2*⌈θ*n⌉₊) := by
          rw [mul_comm (Real.log 2),Real.exp_nat_mul,Real.exp_log two_pos]
      _ ≤ Real.exp (Real.log 2+γ/2*n) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left r l.le
          have := mul_le_mul_of_nonneg_right t2 (Nat.cast_nonneg (α := ℝ) n)
          linarith
      _ = 2*Real.exp (γ/2*n) := by rw [Real.exp_add,Real.exp_log two_pos]
      _ ≤ Real.exp (γ/2*n)*Real.exp (γ/2*n) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A mean above G·a needs a return word with a value above a. -/
lemma word_of_mean {F : List Bool → ℝ} {n G : ℕ} {a : ℝ} (h0 : 0 ≤ a) (h : G*a < SM F n G) :
    ∃ V : List Bool, DB.Smooth V ∧ V ≠ [] ∧ V.length ≤ G ∧ a < F V := by
  by_contra q
  push Not at q
  refine absurd h (not_lt.2 ?_)
  have one (T : List Bool) (hT : T ∈ KS n) (i : ℕ) : rs' F G (Wty T) i ≤ G*a := by
    refine (Finset.sum_le_card_nsmul _ _ a fun l hl => ?_).trans (by simp)
    split_ifs with c
    · have l1 := Finset.mem_Icc.1 hl
      have len : (((Wty T).drop i).take l).length = l := by
        rw [List.length_take,List.length_drop]; omega
      refine q _ ?_ (fun e => ?_) (by omega)
      · refine DB.smooth_infix ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix) ?_
        cases T with
        | nil => simp [mem_KS] at hT
        | cons b t => exact DZ.smooth_W b t
      · rw [e] at len; simp at len; omega
    · exact h0
  calc SM F n G ≤ ∑ T ∈ KS n, ∑ i ∈ Finset.range (Wty T).length,
        (val ((Wty T).getD i false):ℝ)/3^(n+1)*(G*a) :=
      Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (one T hT i) (by positivity)
    _ = G*a := by simp_rw [← Finset.sum_mul]; rw [SM_total,one_mul]

/-- A word that fixes a column has even length. -/
lemma even_of_fixn {n : ℕ} (hn : 1 ≤ n) {V : List Bool} (h : 0 < fixn val n V) : Even V.length := by
  by_contra q
  have e : pr n (fun s => ∀ m < n, 2 ∣ Ln val V s m) = pr n (fun _ => False) :=
    pr_congr n fun s _ => ⟨fun k => q (by
      have := k 0 hn
      rw [Ln_zero] at this
      exact even_iff_two_dvd.2 this),False.elim⟩
  rw [fixn_eq,e,pr_false (n := n) fun _ => not_false] at h
  exact lt_irrefl _ h

/-- From the mean form to one word. -/
lemma word_step {n : ℕ} (hn : 1 ≤ n) {γ γ' η κ : ℝ} (g : γ' ≤ γ) (k : γ'+η < κ)
    (h : Real.exp (-η*n) ≤ SM (fixn val n) n ⌊Real.exp (γ'*n)⌋₊) :
    ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-κ*n) ≤ fixn val n V := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have f := Nat.floor_le (Real.exp_pos (γ'*n)).le
  have lt : (⌊Real.exp (γ'*n)⌋₊:ℝ)*Real.exp (-κ*n) < SM (fixn val n) n ⌊Real.exp (γ'*n)⌋₊ := by
    refine lt_of_lt_of_le ((mul_le_mul_of_nonneg_right f (Real.exp_pos _).le).trans_lt ?_) h
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_right k n0; linarith)
  obtain ⟨V,a,b,c,d⟩ := word_of_mean (Real.exp_pos _).le lt
  refine ⟨V,a,even_of_fixn hn ((Real.exp_pos _).trans d),b,?_,d.le⟩
  exact ((Nat.cast_le.2 c).trans f).trans (Real.exp_le_exp.2 (by gcongr))

/-- **Theorem 2(a)**, from the conclusion of (b) for infinitely many n. -/
theorem theorem_two_a' {γ κ : ℝ} (hγ : 0 < γ) (hκ : dl < κ)
    (H : ∀ γ' η : ℝ, 0 < γ' → dl < η →
      ∃ᶠ n : ℕ in atTop, Real.exp (-η*n) ≤ SM (fixn val n) n ⌊Real.exp (γ'*n)⌋₊) :
    ∃ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-κ*n) ≤ fixn val n V := by
  refine ((H (min γ ((κ-dl)/4)) ((κ+dl)/2) (lt_min hγ (by linarith)) (by linarith)).and_eventually
    (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨a,n1⟩
  exact word_step n1 (min_le_left _ _) (by have := min_le_right γ ((κ-dl)/4); linarith) a

/-- **Theorem 2(a)**. -/
theorem theorem_two_a (h : bal = 0) {γ κ : ℝ} (hγ : 0 < γ) (hκ : dl < κ) :
    ∀ᶠ n : ℕ in atTop, ∃ V : List Bool, DB.Smooth V ∧ Even V.length ∧ V ≠ [] ∧
      (V.length:ℝ) ≤ Real.exp (γ*n) ∧ Real.exp (-κ*n) ≤ fixn val n V := by
  filter_upwards [theorem_two_b h (lt_min hγ (show 0 < (κ-dl)/4 by linarith))
    (show dl < (κ+dl)/2 by linarith),eventually_ge_atTop 1] with n a n1
  exact word_step n1 (min_le_left _ _) (by have := min_le_right γ ((κ-dl)/4); linarith) a

end Kol.Sr
#print axioms Kol.Sr.SM_total
#print axioms Kol.Sr.theorem_two_b
#print axioms Kol.Sr.theorem_two_a
