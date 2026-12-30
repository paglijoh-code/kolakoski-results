import RmFlat
import RmMax
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! structure/rate-and-morphicity, section 5: windows of a tile (Theorem 6). -/
namespace Kol.Rm
open Finset Kol.Lc.Cut
open Kol.Lc (Ray)
variable {k m n N' H : ℕ} {Δ : ℕ → ℝ} {w : List Bool}

/-- Hoeffding's lemma for two values. -/
lemma hoeffding {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (pq : p+q = 1) (δ l : ℝ) :
    p*Real.exp (l*(q*δ))+q*Real.exp (l*(-(p*δ))) ≤ Real.exp (l^2*δ^2/8) := by
  open MeasureTheory ProbabilityTheory in
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac (q*δ)+ENNReal.ofReal q • Measure.dirac (-(p*δ))
  have pr : IsProbabilityMeasure μ := ⟨by
    simp only [μ,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add p0 q0,pq,ENNReal.ofReal_one]⟩
  have I (f : ℝ → ℝ) : ∫ x, f x ∂μ = p*f (q*δ)+q*f (-(p*δ)) := by
    have i (a c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (i _ _) (i _ _),integral_smul_measure,integral_smul_measure,
      integral_dirac,integral_dirac,ENNReal.toReal_ofReal p0,ENNReal.toReal_ofReal q0]
    rfl
  have ae : ∀ᵐ x ∂μ, id x ∈ Set.Icc (min (q*δ) (-(p*δ))) (max (q*δ) (-(p*δ))) := by
    refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩
    · rw [ae_dirac_eq]; exact ⟨min_le_left _ _,le_max_left _ _⟩
    · rw [ae_dirac_eq]; exact ⟨min_le_right _ _,le_max_right _ _⟩
  have z : ∫ x, id x ∂μ = 0 := by rw [I]; simp only [id]; ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable ae z).mgf_le l
  rw [mgf,I fun x => Real.exp (l*id x)] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  push_cast
  rw [max_sub_min_eq_abs,show -(p*δ)-q*δ = -((p+q)*δ) by ring,pq,one_mul,abs_neg,Real.norm_eq_abs,abs_abs,
    div_pow,sq_abs]
  ring

/-- The budget below the code N. -/
noncomputable def bud (Δ : ℕ → ℝ) (k N : ℕ) : ℝ := ∑ n ∈ Ico (2*k) N, Δ (n/2)^2

lemma bud_nonneg (Δ : ℕ → ℝ) (k N : ℕ) : 0 ≤ bud Δ k N := sum_nonneg fun _ _ => sq_nonneg _

lemma bud_split (h1 : n < N') (h2 : k ≤ n/2) : bud Δ k n+Δ (n/2)^2 ≤ bud Δ k N' := by
  unfold bud
  rw [← sum_Ico_succ_top (show 2*k ≤ n by omega) fun n => Δ (n/2)^2]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h1) fun _ _ _ => sq_nonneg _

/-- **(5.1)**: x i is the bias of the block at the site i. -/
theorem five_one (h : Pt k Δ m N' w) : ∃ x : ℕ → ℝ,
    (∀ s ≤ w.length, |∑ i ∈ range s, x i-(d (w.take s):ℝ)| ≤ 2*m) ∧ ∑ i ∈ range w.length, x i = d w ∧
    ∀ l : ℝ, ∑ i ∈ range w.length, Real.exp (l*(x i-be w)) ≤
      w.length*Real.exp (l^2*bud Δ k N'/8) := by
  induction h with
  | block N w h0 hm =>
    refine ⟨fun _ => be w,fun s hs => ?_,?_,fun l => ?_⟩
    · have a := be_mul (w.take s)
      rw [List.length_take,min_eq_left hs] at a
      rw [sum_const,card_range,nsmul_eq_mul,← a,
        show s*be w-be (w.take s)*s = (be w-be (w.take s))*s by ring,abs_mul,Nat.abs_cast]
      have b := (abs_sub (be w) (be (w.take s))).trans (add_le_add (be_abs w) (be_abs _))
      have s1 : (s:ℝ) ≤ m := by exact_mod_cast hs.trans hm
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    · rw [sum_const,card_range,nsmul_eq_mul,mul_comm,be_mul]
    · simp only [sub_self]
      rw [mul_zero,Real.exp_zero,sum_const,card_range,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left (Real.one_le_exp ?_) (Nat.cast_nonneg _)
      have := bud_nonneg Δ k N; positivity
  | split N n u v h1 h2 h3 hu hv ihu ihv =>
    obtain ⟨x,x1,x2,x3⟩ := ihu
    obtain ⟨y,y1,y2,y3⟩ := ihv
    have L0 : (0:ℝ) < u.length := by exact_mod_cast List.length_pos_iff.2 hu.ne
    have R0 : (0:ℝ) < v.length := by exact_mod_cast List.length_pos_iff.2 hv.ne
    have e1 := be_first (B := v) hu.ne
    have e2 := be_second (A := u) hv.ne
    let z : ℕ → ℝ := fun i => if i < u.length then x i else y (i-u.length)
    have z1 (i : ℕ) (hi : i < u.length) : z i = x i := ite_eq_left hi
    have z2 (i : ℕ) : z (u.length+i) = y i := by
      simp only [z]; rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have sp (t : ℕ) (f : ℝ → ℝ) : ∑ i ∈ range (u.length+t), f (z i) =
        ∑ i ∈ range u.length, f (x i)+∑ i ∈ range t, f (y i) := by
      rw [sum_range_add]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [z1 i (mem_range.1 hi)]
      · exact sum_congr rfl fun i _ => by rw [z2]
    refine ⟨z,fun s hs => ?_,?_,fun l => ?_⟩
    · by_cases c : s ≤ u.length
      · rw [List.take_append_of_le_length c,sum_congr rfl fun i hi => z1 i ((mem_range.1 hi).trans_le c)]
        exact x1 s c
      · obtain ⟨t,rfl⟩ : ∃ t, s = u.length+t := ⟨s-u.length,by omega⟩
        have a := y1 t (by rw [List.length_append] at hs; omega)
        have b := sp t id
        simp only [id] at b
        rw [List.take_length_add_append,d_append,b,x2]
        push_cast
        rwa [add_sub_add_left_eq_sub]
    · have b := sp v.length id
      simp only [id] at b
      rw [List.length_append,b,x2,y2,d_append]; push_cast; rfl
    · rw [List.length_append,sp v.length fun r => Real.exp (l*(r-be (u++v)))]
      set M : ℝ := (u.length:ℝ)+v.length with hM
      have M0 : 0 < M := by positivity
      set δ := be u-be v
      have f1 : be u-be (u++v) = v.length/M*δ := by simp only [δ]; linarith
      have f2 : be v-be (u++v) = -(u.length/M*δ) := by simp only [δ]; linarith
      have g1 : ∑ i ∈ range u.length, Real.exp (l*(x i-be (u++v))) =
          Real.exp (l*(v.length/M*δ))*∑ i ∈ range u.length, Real.exp (l*(x i-be u)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [← Real.exp_add,← f1]; congr 1; ring
      have g2 : ∑ i ∈ range v.length, Real.exp (l*(y i-be (u++v))) =
          Real.exp (l*(-(u.length/M*δ)))*∑ i ∈ range v.length, Real.exp (l*(y i-be v)) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [← Real.exp_add,← f2]; congr 1; ring
      rw [g1,g2]
      have a1 := mul_le_mul_of_nonneg_left (x3 l) (Real.exp_nonneg (l*(v.length/M*δ)))
      have a2 := mul_le_mul_of_nonneg_left (y3 l) (Real.exp_nonneg (l*(-(u.length/M*δ))))
      have hh := hoeffding (p := u.length/M) (q := v.length/M) (by positivity) (by positivity)
        (by rw [← add_div,← hM,div_self M0.ne']) δ l
      have dd : δ^2 ≤ Δ (n/2)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have bb : l^2*δ^2/8+l^2*bud Δ k n/8 ≤ l^2*bud Δ k N/8 := by
        have := mul_le_mul_of_nonneg_left (bud_split (Δ := Δ) h1 h2) (sq_nonneg l)
        have := mul_le_mul_of_nonneg_left dd (sq_nonneg l)
        linarith
      have e := Real.exp_le_exp.2 bb
      rw [Real.exp_add] at e
      set Z := Real.exp (l^2*bud Δ k n/8)
      have c1 := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (l^2*bud Δ k n/8))
      have c2 := mul_le_mul_of_nonneg_left (c1.trans e) M0.le
      have c3 : M*((u.length/M*Real.exp (l*(v.length/M*δ))+v.length/M*Real.exp (l*(-(u.length/M*δ))))*Z) =
          Real.exp (l*(v.length/M*δ))*(u.length*Z)+Real.exp (l*(-(u.length/M*δ)))*(v.length*Z) := by
        field_simp
      push_cast
      rw [← hM]
      linarith

/-- V in Theorem 6. -/
noncomputable def VV (k H : ℕ) : ℝ := 484*∑ m ∈ Ico ((k+3)/4-1) (H-1), ee m^2+125*(0.892:ℝ)^(2*k)

lemma VV_pos (k H : ℕ) : 0 < VV k H := by
  have := sum_nonneg fun m (_ : m ∈ Ico ((k+3)/4-1) (H-1)) => sq_nonneg (ee m)
  unfold VV; positivity

lemma halves (f : ℕ → ℝ) (k j : ℕ) : ∑ n ∈ Ico (2*k) (2*(k+j)), f (n/2) = 2*∑ h ∈ Ico k (k+j), f h := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(k+(j+1)) = 2*(k+j)+1+1 by ring,sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),ih,
      ← add_assoc,sum_Ico_succ_top (by omega),show 2*(k+j)/2 = k+j by omega,
      show (2*(k+j)+1)/2 = k+j by omega]
    ring

lemma bud_le (hk : 1 ≤ k) (h : k ≤ H) : bud (Dl k) k (2*H)/4 ≤ VV k H := by
  obtain ⟨j,rfl⟩ : ∃ j, H = k+j := ⟨H-k,by omega⟩
  unfold bud
  rw [halves (fun h => Dl k h^2)]
  have one : ∑ h ∈ Ico k (k+j), Dl k h^2 ≤
      242*∑ h ∈ Ico k (k+j), st (fk k) h^2+50*∑ h ∈ Ico k (k+j), ((0.892:ℝ)^2)^h := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    unfold Dl; rw [← pow_mul,mul_comm 2 h,pow_mul]
    nlinarith [sq_nonneg (11*st (fk k) h-5*(0.892:ℝ)^h)]
  have two : ∑ h ∈ Ico k (k+j), st (fk k) h^2 ≤ 4*∑ h ∈ range (k+j), fk k h^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _)
      (five_fin (fk_nonneg k) (fk_two k) (ite_eq_right (by omega)) (k+j))
    rw [mem_range]; exact (mem_Ico.1 hx).2
  have three : ∑ h ∈ range (k+j), fk k h^2 = ∑ m ∈ Ico ((k+3)/4-1) (k+j-1), ee m^2 := by
    rw [range_eq_Ico,← sum_Ico_consecutive _ (Nat.zero_le _) (show (k+3)/4 ≤ k+j by omega),
      sum_eq_zero fun h hh => by
        rw [fk,ite_eq_right (by have := (mem_Ico.1 hh).2; omega)]; norm_num,zero_add]
    have := sum_Ico_add' (fun h => fk k h^2) ((k+3)/4-1) (k+j-1) 1
    rw [show (k+3)/4-1+1 = (k+3)/4 by omega,show k+j-1+1 = k+j by omega] at this
    rw [← this]
    exact sum_congr rfl fun m hm => by
      rw [fk,ite_eq_left (by have := (mem_Ico.1 hm).1; omega),eta_ee]
  have four : ∑ h ∈ Ico k (k+j), ((0.892:ℝ)^2)^h ≤ 0.892^(2*k)*5 := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,pow_mul]
    simp only [pow_add]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sum_le_hasSum (range j) (fun i _ => by positivity)
      (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 0.892^2 by norm_num) (by norm_num))
    exact this.trans (by norm_num)
  rw [three] at two
  unfold VV
  linarith

open Classical in
/-- **Theorem 6**: the windows of n letters in a 2-tile of height H. -/
theorem six (hk : 8 ≤ k) (hH : k ≤ H) (y : Ray) (n0 : 1 ≤ n) (hn : n ≤ (ex H y).length) (t : ℝ) :
    (((range ((ex H y).length-n+1)).filter fun s =>
      t ≤ |be (((ex H y).drop s).take n)-psi H y|).card:ℝ) ≤
    2*(ex H y).length*Real.exp (-(max (t-2^(k+3)/n) 0)^2/(2*VV k H)) := by
  set w := ex H y
  set u := t-2^(k+3)/n with hu
  have V0 := VV_pos k H
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  by_cases c : u ≤ 0
  · rw [max_eq_right c]
    have : (((range (w.length-n+1)).filter fun s => t ≤ |be ((w.drop s).take n)-psi H y|).card:ℝ) ≤
        w.length := by
      refine Nat.cast_le.2 ((card_filter_le _ _).trans ?_)
      rw [card_range]; omega
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) w.length]
  push Not at c
  rw [max_eq_left c.le]
  obtain ⟨x,x1,_,x3⟩ := five_one (lemma_four hk H y)
  have cen : be w = psi H y := rfl
  let A (s : ℕ) : ℝ := (∑ i ∈ range n, x (s+i))/n
  have near (s : ℕ) (hs : s ∈ range (w.length-n+1)) : |be ((w.drop s).take n)-A s| ≤ 2^(k+3)/n := by
    have hs := mem_range.1 hs
    have a := x1 s (by change s ≤ w.length; omega)
    have b := x1 (s+n) (by change s+n ≤ w.length; omega)
    have m := be_mul ((w.drop s).take n)
    rw [List.length_take,List.length_drop,min_eq_left (by omega)] at m
    rw [List.take_add,d_append,sum_range_add] at b
    have e : be ((w.drop s).take n)-A s = (d ((w.drop s).take n)-∑ i ∈ range n, x (s+i))/n := by
      rw [← m]; simp only [A]; field_simp
    rw [e,abs_div,Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ n0'.le
    have t := abs_sub (∑ i ∈ range s, x i-(d (w.take s):ℝ))
      (∑ i ∈ range s, x i+∑ i ∈ range n, x (s+i)-((d (w.take s)+d ((w.drop s).take n):ℤ):ℝ))
    push_cast at t a b
    rw [show ∑ i ∈ range s, x i-(d (w.take s):ℝ)-(∑ i ∈ range s, x i+∑ i ∈ range n, x (s+i)-
      ((d (w.take s):ℝ)+d ((w.drop s).take n))) = d ((w.drop s).take n)-∑ i ∈ range n, x (s+i) by ring] at t
    have : (2:ℝ)^(k+3) = 2*2^(k+1)+2*2^(k+1) := by ring
    linarith
  have mom (l : ℝ) : ∑ s ∈ range (w.length-n+1), Real.exp (l*(A s-be w)) ≤
      w.length*Real.exp (l^2*VV k H/2) := by
    have one (s : ℕ) : Real.exp (l*(A s-be w)) ≤ (∑ i ∈ range n, Real.exp (l*(x (s+i)-be w)))/n := by
      have := convexOn_exp.map_sum_le (t := range n) (w := fun _ => (1:ℝ)/n)
        (p := fun i => l*(x (s+i)-be w)) (fun _ _ => by positivity)
        (by rw [sum_const,card_range,nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at this
      rw [← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at this
      have e : 1/(n:ℝ)*(l*(∑ i ∈ range n, x (s+i)-n*be w)) = l*(A s-be w) := by
        simp only [A]; field_simp
      rw [e] at this
      exact this.trans_eq (by ring)
    refine (sum_le_sum fun s _ => one s).trans ?_
    rw [← sum_div,sum_comm,div_le_iff₀ n0']
    have two (i : ℕ) (hi : i ∈ range n) : ∑ s ∈ range (w.length-n+1), Real.exp (l*(x (s+i)-be w)) ≤
        w.length*Real.exp (l^2*VV k H/2) := by
      have hi := mem_range.1 hi
      have e : ∑ s ∈ range (w.length-n+1), Real.exp (l*(x (s+i)-be w)) =
          ∑ r ∈ Ico i (w.length-n+1+i), Real.exp (l*(x r-be w)) := by
        rw [range_eq_Ico,sum_Ico_add' (fun r => Real.exp (l*(x r-be w))),zero_add]
      rw [e]
      refine (sum_le_sum_of_subset_of_nonneg (fun r hr => mem_range.2 ?_) fun _ _ _ =>
        Real.exp_nonneg _).trans ((x3 l).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Nat.cast_nonneg _)))
      · have := (mem_Ico.1 hr).2; change r < w.length; omega
      · have := mul_le_mul_of_nonneg_left (bud_le (by omega) hH) (sq_nonneg l)
        linarith
    refine (sum_le_sum two).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]; ring
  -- one side
  have side (σ : ℝ) : (((range (w.length-n+1)).filter fun s => u ≤ σ*(A s-be w)).card:ℝ) ≤
      w.length*Real.exp ((σ^2-2)*u^2/(2*VV k H)) := by
    have a := card_nsmul_le_sum ((range (w.length-n+1)).filter fun s => u ≤ σ*(A s-be w))
      (fun s => Real.exp (u/VV k H*σ*(A s-be w))) (Real.exp (u/VV k H*u)) fun s hs => by
        have := mul_le_mul_of_nonneg_left (mem_filter.1 hs).2 (div_pos c V0).le
        refine Real.exp_le_exp.2 (this.trans_eq (by ring))
    have b := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun s => u ≤ σ*(A s-be w))
      (range (w.length-n+1))) fun s _ _ => Real.exp_nonneg (u/VV k H*σ*(A s-be w))).trans (mom _)
    rw [nsmul_eq_mul] at a
    have e : (σ^2-2)*u^2/(2*VV k H) = (u/VV k H*σ)^2*VV k H/2-u/VV k H*u := by field_simp
    rw [e,Real.exp_sub,mul_div_assoc',le_div_iff₀ (Real.exp_pos _)]
    exact a.trans b
  have sub : ((range (w.length-n+1)).filter fun s => t ≤ |be ((w.drop s).take n)-psi H y|) ⊆
      ((range (w.length-n+1)).filter fun s => u ≤ 1*(A s-be w)) ∪
      ((range (w.length-n+1)).filter fun s => u ≤ (-1)*(A s-be w)) := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_filter.1 hs
    have a := near s h1
    have b := abs_sub_le (be ((w.drop s).take n)) (A s) (be w)
    rw [← cen] at h2
    rw [mem_union,mem_filter,mem_filter]
    have q : u ≤ |A s-be w| := by linarith
    rcases le_abs.1 q with q | q
    · left; exact ⟨h1,by linarith⟩
    · right; exact ⟨h1,by linarith⟩
  have f := (card_le_card sub).trans (card_union_le _ _)
  have f' := Nat.cast_le (α := ℝ).2 f
  push_cast at f'
  have s1 := side 1
  have s2 := side (-1)
  rw [show ((1:ℝ)^2-2)*u^2 = -u^2 by ring] at s1
  rw [show ((-1:ℝ)^2-2)*u^2 = -u^2 by ring] at s2
  linarith

end Kol.Rm
