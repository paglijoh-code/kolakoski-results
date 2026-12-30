import EsOne
import SrCorR

/-! even-stretches, Theorem 2: the signed form. -/
namespace Kol.Es
open Real Set

/-- The binary entropy lies above the parabola with the same maximum. -/
theorem parabola {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 4*p*(1-p)*log 2 ≤ binEntropy p := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have L : 0 < log 2 := by linarith
  let f (p : ℝ) : ℝ := binEntropy p-4*log 2*(p-p^2)
  have fc : Continuous f := by simp only [f]; fun_prop
  have d1 (x : ℝ) (a : 0 < x) (b : x < 1) : HasDerivAt f (log (1-x)-log x-4*log 2*(1-2*x)) x := by
    have q := ((hasDerivAt_id x).sub ((hasDerivAt_id x).pow 2)).const_mul (4*log 2)
    exact ((hasDerivAt_binEntropy a.ne' b.ne).sub q).congr_deriv (by simp)
  have d2 (x : ℝ) (a : 0 < x) (b : x < 1) :
      HasDerivAt (fun x => log (1-x)-log x-4*log 2*(1-2*x)) (8*log 2-1/(x*(1-x))) x := by
    have p := ((hasDerivAt_id x).const_sub 1).log (sub_pos.2 b).ne'
    have q := (((hasDerivAt_id x).const_mul 2).const_sub 1).const_mul (4*log 2)
    refine ((p.sub (hasDerivAt_log a.ne')).sub q).congr_deriv ?_
    have := (sub_pos.2 b).ne'
    have := a.ne'
    simp only [id]; field_simp; ring
  have half : f (1/2) = 0 := by
    simp only [f]; rw [one_div,binEntropy_two_inv]; ring
  have sym (x : ℝ) : f (1-x) = f x := by simp only [f]; rw [binEntropy_one_sub]; ring
  set r := √(1-1/(2*log 2)) with hr
  have n0 : 0 ≤ 1-1/(2*log 2) := by
    rw [sub_nonneg,div_le_one (by linarith)]; linarith
  have r2 : r^2 = 1-1/(2*log 2) := sq_sqrt n0
  have r0 : 0 ≤ r := sqrt_nonneg _
  have r1 : r < 1 := by
    have : 0 < 1/(2*log 2) := by positivity
    nlinarith
  set a := (1-r)/2 with ha
  have aa : a*(1-a) = 1/(8*log 2) := by
    have : a*(1-a) = (1-r^2)/4 := by rw [ha]; ring
    rw [this,r2]; field_simp; ring
  have a0 : 0 < a := by rw [ha]; linarith
  have ah : a ≤ 1/2 := by rw [ha]; linarith
  have mid (x : ℝ) (p : a ≤ x) (q : x ≤ 1-a) : 0 ≤ f x := by
    have c : ConvexOn ℝ (Icc a (1-a)) f := by
      refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => log (1-x)-log x-4*log 2*(1-2*x))
        (f'' := fun x => 8*log 2-1/(x*(1-x))) (convex_Icc _ _) fc.continuousOn ?_ ?_ ?_
      all_goals intro y hy; rw [interior_Icc] at hy
      · exact (d1 y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
      · exact (d2 y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
      · have g : 1/(8*log 2) ≤ y*(1-y) := by rw [← aa]; nlinarith [hy.1,hy.2]
        have := one_div_le_one_div_of_le (by positivity) g
        rw [one_div_one_div] at this
        change 0 ≤ 8*log 2-1/(y*(1-y)); linarith
    have := c.2 (show x ∈ Icc a (1-a) from ⟨p,q⟩) (show 1-x ∈ Icc a (1-a) from ⟨by linarith,by linarith⟩)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1/2*x+1/2*(1-x) = 1/2 by ring,half,sym] at this
    linarith
  have low (x : ℝ) (p : 0 ≤ x) (q : x ≤ a) : 0 ≤ f x := by
    have c : ConcaveOn ℝ (Icc 0 a) f := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => log (1-x)-log x-4*log 2*(1-2*x))
        (f'' := fun x => 8*log 2-1/(x*(1-x))) (convex_Icc _ _) fc.continuousOn ?_ ?_ ?_
      all_goals intro y hy; rw [interior_Icc] at hy
      · exact (d1 y hy.1 (by linarith [hy.2])).hasDerivWithinAt
      · exact (d2 y hy.1 (by linarith [hy.2])).hasDerivWithinAt
      · have g : y*(1-y) ≤ 1/(8*log 2) := by rw [← aa]; nlinarith [hy.1,hy.2]
        have := one_div_le_one_div_of_le (mul_pos hy.1 (by linarith [hy.2])) g
        rw [one_div_one_div] at this
        change 8*log 2-1/(y*(1-y)) ≤ 0; linarith
    have t := c.2 (show 0 ∈ Icc 0 a from ⟨le_rfl,a0.le⟩) (show a ∈ Icc 0 a from ⟨a0.le,le_rfl⟩)
      (show 0 ≤ 1-x/a from sub_nonneg.2 ((div_le_one a0).2 q)) (show 0 ≤ x/a from div_nonneg p a0.le) (by ring)
    simp only [smul_eq_mul] at t
    rw [mul_zero,zero_add,div_mul_cancel₀ _ a0.ne',show f 0 = 0 by simp [f],mul_zero,zero_add] at t
    exact (mul_nonneg (div_nonneg p a0.le) (mid a le_rfl (by linarith))).trans t
  have : 0 ≤ f p := by
    rcases le_total p a with h | h
    · exact low p h0 h
    rcases le_total p (1-a) with k | k
    · exact mid p h k
    · rw [← sym]; exact low _ (by linarith) (by linarith)
  simp only [f] at this; linarith

/-- The same for two counts a, b in a tile of length s. -/
lemma pair_low {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    0 ≤ a*(-log (a/s/(a/s+b/s))-log 2*(1-((a/s-b/s)/(a/s+b/s))^2))+
      b*(-log (b/s/(a/s+b/s))-log 2*(1-((a/s-b/s)/(a/s+b/s))^2)) := by
  rcases (add_nonneg ha hb).eq_or_lt with z | z
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simp
  have e1 : a/s/(a/s+b/s) = a/(a+b) := by field_simp
  have e2 : b/s/(a/s+b/s) = 1-a/(a+b) := by field_simp; ring
  have e3 : ((a/s-b/s)/(a/s+b/s))^2 = 1-4*(a/(a+b))*(1-a/(a+b)) := by field_simp; ring
  have t := parabola (div_nonneg ha z.le) ((div_le_one z).2 (by linarith))
  rw [e1,e2,e3]
  set p := a/(a+b) with hp
  have ea : a = (a+b)*p := by rw [hp]; field_simp
  have eb : b = (a+b)*(1-p) := by linarith
  rw [binEntropy,log_inv,log_inv] at t
  have : a*(-log p-log 2*(1-(1-4*p*(1-p))))+b*(-log (1-p)-log 2*(1-(1-4*p*(1-p)))) =
      (a+b)*(p*-log p+(1-p)*-log (1-p)-4*p*(1-p)*log 2) := by
    calc _ = (a+b)*p*(-log p-log 2*(1-(1-4*p*(1-p))))+
          (a+b)*(1-p)*(-log (1-p)-log 2*(1-(1-4*p*(1-p)))) := by rw [← ea,← eb]
      _ = _ := by ring
  rw [this]
  exact mul_nonneg z.le (by linarith)
end Kol.Es

namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.Sr (Fm fm_kz ms ms_pos Hc Hc_mono log_ln_int NN_pos share_eq kz_const fq fq_nonneg fq_sum fq_pos)
variable {x : ℤ → Bool} {η : Law}

/-! ### (3.2): the last letter is rarely decided -/
/-- −log of the share of the last entry, given the tile and the other entries. -/
noncomputable def RR (d : ℕ) (T u : List Bool) : ℝ :=
  -Real.log (qq d T u/(qq d T (u.dropLast++[false])+qq d T (u.dropLast++[true])))
/-- β². -/
noncomputable def bb (d : ℕ) (T u : List Bool) : ℝ :=
  ((qq d T (u.dropLast++[false])-qq d T (u.dropLast++[true]))/
    (qq d T (u.dropLast++[false])+qq d T (u.dropLast++[true])))^2

lemma qq_nonneg (d : ℕ) (T u : List Bool) : 0 ≤ qq d T u := by unfold qq; positivity
lemma bb_nonneg (d : ℕ) (T u : List Bool) : 0 ≤ bb d T u := sq_nonneg _
lemma bb_le (d : ℕ) (T u : List Bool) : bb d T u ≤ 1 := by
  have a := qq_nonneg d T (u.dropLast++[false])
  have b := qq_nonneg d T (u.dropLast++[true])
  unfold bb
  rw [sq_le_one_iff_abs_le_one,abs_div,abs_of_nonneg (add_nonneg a b)]
  exact div_le_one_of_le₀ (abs_le.2 ⟨by linarith,by linarith⟩) (add_nonneg a b)

lemma fm_ph (n : ℕ) : Fm fun x => FG.ph (n+1) x := by
  have := (fm_kz (n+1)).comp fun v => v.getLastD false
  refine ⟨toFinite _,fun i => ?_⟩
  have k := this.meas i
  simp only [kz_succ,List.getLastD_concat] at k; exact k

lemma kz_ka (m : ℕ) (x : ℤ → Bool) : kz (m+1) x = ka m x++[FG.ph (m+1) x] := rfl
lemma kz_drop (m : ℕ) (x : ℤ → Bool) : (kz (m+1) x).dropLast = ka m x := by
  rw [kz_ka]; exact List.dropLast_concat
lemma Lty_twin {v : List Bool} (h : v ≠ []) (a b : Bool) : Lty (v++[a]) = Lty (v++[b]) := by
  rw [Lty_snoc h,Lty_snoc h]

/-- The mass of the first entries is the sum over the last one. -/
lemma ka_split (hη : η ∈ MX) (m : ℕ) (v : List Bool) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    η.real ({y | ka m y = v} ∩ E) =
      η.real ({y | kz (m+1) y = v++[false]} ∩ E)+η.real ({y | kz (m+1) y = v++[true]} ∩ E) := by
  have := MX.prob hη
  rw [← measureReal_union _ ((measurableSet_kz_eq (m+1) _).inter hE)]
  · congr 1; ext y
    simp only [mem_inter_iff,mem_union,mem_ofPred_eq,kz_ka,List.append_singleton_inj]
    cases FG.ph (m+1) y <;> simp
  · refine Set.disjoint_left.2 fun y a b => ?_
    have a : kz (m+1) y = v++[false] := a.1
    have b : kz (m+1) y = v++[true] := b.1
    rw [a,List.append_singleton_inj] at b
    exact absurd b.2 (by decide)

lemma ls_cond (hη : η ∈ MX) (m : ℕ) : ∀ᵐ x ∂η, -Real.log (sh η (m+1) x) =
    -Real.log (ms η (fun y => (FG.ph (m+1) y,ka m y)) x/ms η (ka m) x) := by
  have := MX.prob hη
  filter_upwards [Sr.step_law hη m,fq_pos hη (m+1),ms_pos (μ := η) (fm_ka m)] with x a b c
  have e1 : ms η (fun y => (FG.ph (m+1) y,ka m y)) x =
      Sr.aa η (m+1)*Lty (kz (m+1) x)*fq η (m+1) (kz (m+1) x) := by
    rw [← Sr.five_one' hη]; unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,Prod.mk_inj,kz_ka,List.append_singleton_inj,and_comm]
  have ne : ka m x ≠ [] := by
    intro h; have := length_kz m (DD x); rw [show kz m (DD x) = [] from h] at this; simp at this
  have e2 : ms η (ka m) x = Sr.aa η (m+1)*Lty (kz (m+1) x)*fq (Palm η) m (kz m (DD x)) := by
    have s := ka_split hη m (ka m x) MeasurableSet.univ
    simp only [inter_univ] at s
    rw [Sr.five_one' hη,Sr.five_one' hη] at s
    change _ = _*fq (Palm η) m (ka m x)
    rw [ms,s,← Sr.five_two hη,kz_ka,Lty_twin ne (FG.ph (m+1) x) false,Lty_twin ne true false]; ring
  have p := Sr.aa_pos (m+1) hη
  have q : 0 < Lty (kz (m+1) x) := Lty_pos _ (by rw [kz_ka]; simp)
  have q' : (0:ℝ) < Lty (kz (m+1) x) := Nat.cast_pos.2 q
  rw [e2] at c
  have r := pos_of_mul_pos_right c (mul_pos p q').le
  rw [e1,e2,mul_div_mul_left _ _ (mul_pos p q').ne',Real.log_div b.ne' r.ne']
  linarith

/-- Given the tile, the law of the last entry does not depend on the component. -/
lemma cond_tile (hη : η ∈ MX) (m d : ℕ) :
    Hc η (fun x => FG.ph (m+1) x) (fun x => (ka m x,kz (m+1+d) x)) =
      ∫ x, RR d (kz (m+1+d) x) (kz (m+1) x) ∂η := by
  have := MX.prob hη
  refine integral_congr_ae ?_
  have h := Nat.le_add_right (m+1) d
  filter_upwards [ae_Xs hη,ms_pos (μ := η) (fm_kz (m+1+d))] with x hx p
  have M := (fm_kz (m+1+d)).meas (kz (m+1+d) x)
  have g (u : List Bool) := Sr.pt_mass hη h (fm_kz (m+1+d)) (kz_const _) (fun _ _ _ _ k => k) u hx
  have e1 : ms η (fun y => (FG.ph (m+1) y,(ka m y,kz (m+1+d) y))) x =
      Sr.pt (m+1) (m+1+d) (kz (m+1) x) x*ms η (kz (m+1+d)) x := by
    rw [← g]; unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,mem_inter_iff,Prod.mk_inj,kz_ka m,List.append_singleton_inj]; tauto
  have e2 : ms η (fun y => (ka m y,kz (m+1+d) y)) x =
      (Sr.pt (m+1) (m+1+d) (ka m x++[false]) x+Sr.pt (m+1) (m+1+d) (ka m x++[true]) x)*ms η (kz (m+1+d)) x := by
    rw [add_mul,← g,← g,← ka_split hη m _ M]; unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,mem_inter_iff,Prod.mk_inj]
  have ne : ka m x ≠ [] := by
    intro h; have := length_kz m (DD x); rw [show kz m (DD x) = [] from h] at this; simp at this
  have l := ln_pos (m+1+d) hx
  have w (b : Bool) : Sr.pt (m+1) (m+1+d) (ka m x++[b]) x = qq d (kz (m+1+d) x) (ka m x++[b])*
      ((Lty ((kz (m+1+d) x).take (d+1)):ℝ)*Lty (ka m x++[false])/ln (m+1+d) x) := by
    have t := three_one (m+1) d hx (ka m x++[b])
    rw [Lty_twin ne b false] at t
    rw [← mul_div_assoc,eq_div_iff l.ne',t]; ring
  have k : (Lty ((kz (m+1+d) x).take (d+1)):ℝ)*Lty (ka m x++[false])/ln (m+1+d) x ≠ 0 := by
    have a : 0 < Lty (ka m x++[false]) := Lty_pos _ (by simp)
    have b : 0 < Lty ((kz (m+1+d) x).take (d+1)) := Lty_pos _ (by
      rw [kz_take]; intro h; have := length_kz d (DD^[m+1] x); rw [h] at this; simp at this)
    positivity
  rw [e1,e2,mul_div_mul_right _ _ p.ne',RR,kz_drop,kz_ka m x,w,w,w,← add_mul,mul_div_mul_right _ _ k]

lemma fm_two (n d : ℕ) : Fm fun x => (kz (n+d) x,kz n x) := (fm_kz _).pair (fm_kz _)
lemma int_two [IsFiniteMeasure η] (n d : ℕ) (f : List Bool → List Bool → ℝ) :
    Integrable (fun x => f (kz (n+d) x) (kz n x)) η := (fm_two n d).integrable fun p => f p.1 p.2

/-- ε_{n−1} is at least the mean of the entropy of the last entry inside the tile. -/
theorem eps_ge (m d : ℕ) : ∫ x, RR d (kz (m+1+d) x) (kz (m+1) x) ∂nu ≤ Sr.eps m := by
  rw [Sr.eps_eq,int_comp (Sr.ls_int m),int_comp (int_two (m+1) d (RR d))]
  refine integral_mono_ae (Sr.inner_int (int_two (m+1) d (RR d))) (Sr.inner_int (Sr.ls_int m)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  have e : ∫ x, ls m x ∂Kp ω = Hc (Kp ω) (fun x => FG.ph (m+1) x) (ka m) := by
    refine integral_congr_ae ?_
    filter_upwards [s,ls_cond g.1 m] with x a b
    rw [ls,a,b]
  change _ ≤ ∫ x, ls m x ∂Kp ω
  rw [e,← cond_tile g.1]
  exact Hc_mono (fm_ph m) (fm_ka m) (fm_kz _)

/-- The entropy inside a tile against β². -/
theorem inside (m d : ℕ) : Real.log 2*(1-∫ x, bb d (kz (m+1+d) x) (kz (m+1) x) ∂nu) ≤
    ∫ x, RR d (kz (m+1+d) x) (kz (m+1) x) ∂nu := by
  have key : 0 ≤ ∫ x, (fun T u => RR d T u-Real.log 2*(1-bb d T u)) (kz (m+1+d) x) (kz (m+1) x) ∂nu := by
    rw [site_law (m+1) d fun T u => RR d T u-Real.log 2*(1-bb d T u)]
    refine Finset.sum_nonneg fun t ht => Finset.sum_nonneg fun y _ => ?_
    rw [sum_KS_succ]
    refine Finset.sum_nonneg fun v hv => ?_
    have ne : v ≠ [] := by rintro rfl; have := mem_KS.1 hv; simp at this
    have s : (0:ℝ) < Lty t := Nat.cast_pos.2 (Lty_pos t (by rintro rfl; have := mem_KS.1 ht; simp at this))
    have p := pair_low (a := ct val (Wty t) y (v++[false])) (b := ct val (Wty t) y (v++[true]))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) s
    simp only [RR,bb,List.dropLast_concat,qq_app ht]
    rw [Lty_twin ne true false]
    have := mul_nonneg (show (0:ℝ) ≤ (Lty (v++[false]):ℝ)/(2*3^(m+1+d)) by positivity) p
    refine this.trans_eq ?_
    ring
  have i := int_two (η := nu) (m+1) d (bb d)
  have j := int_two (η := nu) (m+1) d (RR d)
  have i' : Integrable (fun x => 1-bb d (kz (m+1+d) x) (kz (m+1) x)) nu := (integrable_const 1).sub i
  change 0 ≤ ∫ x, (RR d (kz (m+1+d) x) (kz (m+1) x)-Real.log 2*(1-bb d (kz (m+1+d) x) (kz (m+1) x))) ∂nu at key
  rw [integral_sub j (i'.const_mul _),integral_const_mul,integral_sub (integrable_const 1) i] at key
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at key
  linarith

/-- **(3.2)**: 𝔼_P β² ≥ 1 − ε_{n−1}, for n = m+1. -/
theorem three_two (m d : ℕ) :
    1-Sr.eps m/Real.log 2 ≤ ∫ x, bb d (kz (m+1+d) x) (kz (m+1) x) ∂nu := by
  have l := Real.log_pos one_lt_two
  have a := (inside m d).trans (eps_ge m d)
  rw [sub_le_comm,le_div_iff₀ l]; linarith

/-- Z(n,d) ≥ 2ⁿ𝔼_P[((3/2)ⁿ/L_n(u))·q·β²]. -/
theorem Z_site (m d : ℕ) : 2^(m+1)*∫ x, (3/2)^(m+1)/ln (m+1) x*
    (qq d (kz (m+1+d) x) (kz (m+1) x)*bb d (kz (m+1+d) x) (kz (m+1) x)) ∂nu ≤ ZZ (m+1) d := by
  rw [two_one_Z,← change_of_law (m+1) d fun T u => qq d T u*bb d T u]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  refine av_mono fun y _ => ?_
  rw [sum_KS_succ]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [bb,List.dropLast_concat,qq_app ht]
  rw [sub_div (ct val (Wty t) y (v++[false]):ℝ) _ (Lty t:ℝ)]
  have a : 0 ≤ (ct val (Wty t) y (v++[false]):ℝ)/Lty t := by positivity
  have b : 0 ≤ (ct val (Wty t) y (v++[true]):ℝ)/Lty t := by positivity
  generalize (ct val (Wty t) y (v++[false]):ℝ)/Lty t = p at *
  generalize (ct val (Wty t) y (v++[true]):ℝ)/Lty t = q at *
  rcases (add_nonneg a b).eq_or_lt with z | z
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  · have e : p*(p*((p-q)/(p+q))^2)+q*(q*((p-q)/(p+q))^2) = (p^2+q^2)/(p+q)^2*(p-q)^2 := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (by positivity)).2 ?_)
    nlinarith [mul_nonneg a b]

end Kol.Es
#print axioms Kol.Es.three_two
#print axioms Kol.Es.Z_site
