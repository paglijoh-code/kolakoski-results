import RgLaw

/-!
# structure/decoding-group-random-elements, §§5, 6: Theorem E (the transform) and Theorem G
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open MeasureTheory

/-- Riemann sums of a Lipschitz function. -/
lemma riemann {f : ℝ → ℝ} {K : ℝ}
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x-f y| ≤ K*|x-y|)
    {n : ℕ} (hn : 0 < n) :
    |(∑ k ∈ range n, f ((k:ℝ)/n))/n-∫ t in (0:ℝ)..1, f t| ≤ K/n := by
  have np : (0:ℝ) < n := Nat.cast_pos.2 hn
  have K0 : 0 ≤ K := by
    have := hf 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩
    have := (abs_nonneg _).trans this
    norm_num at this; exact this
  have cf : ContinuousOn f (Set.Icc 0 1) := by
    have : LipschitzOnWith (Real.toNNReal K) f (Set.Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ K0,Real.dist_eq,Real.dist_eq]; exact hf x hx y hy
    exact this.continuousOn
  have mem : ∀ k : ℕ, k ≤ n → (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := fun k hk =>
    ⟨by positivity,(div_le_one np).2 (by exact_mod_cast hk)⟩
  have ii : ∀ k, k < n → IntervalIntegrable f volume ((k:ℝ)/n) (((k+1:ℕ):ℝ)/n) := fun k hk => by
    refine (cf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (by push_cast; linarith) np.le)]
    exact Set.Icc_subset_Icc (mem k hk.le).1 (mem (k+1) hk).2
  have s := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)/n) (n := n) ii
  rw [Nat.cast_zero,zero_div,div_self np.ne'] at s
  have each : ∀ k ∈ range n, |f ((k:ℝ)/n)/n-∫ t in ((k:ℝ)/n)..(((k+1:ℕ):ℝ)/n), f t| ≤ K/n/n := fun k hk => by
    have hk := mem_range.1 hk
    have w : ((k+1:ℕ):ℝ)/n-(k:ℝ)/n = 1/n := by push_cast; field_simp; ring
    have c : f ((k:ℝ)/n)/n = ∫ _ in ((k:ℝ)/n)..(((k+1:ℕ):ℝ)/n), f ((k:ℝ)/n) := by
      rw [intervalIntegral.integral_const,w,smul_eq_mul]; ring
    rw [c,← intervalIntegral.integral_sub intervalIntegrable_const (ii k hk)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k:ℝ)/n) (b := ((k+1:ℕ):ℝ)/n)
      (f := fun t => f ((k:ℝ)/n)-f t) (C := K/n) fun t ht => by
        rw [Set.uIoc_of_le (by linarith [show 0 < 1/(n:ℝ) by positivity])] at ht
        rw [Real.norm_eq_abs]
        have ht1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨(mem k hk.le).1.trans ht.1.le,ht.2.trans (mem (k+1) hk).2⟩
        refine (hf _ (mem k hk.le) t ht1).trans ?_
        rw [div_eq_mul_one_div K]
        refine mul_le_mul_of_nonneg_left ?_ K0
        rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
    rw [w,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),Real.norm_eq_abs] at this
    refine this.trans_eq ?_
    ring
  rw [← s,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp

/-- 1/((1 + 2λ)²(1 + 2(1 − t)λ)²). -/
noncomputable def dens (l t : ℝ) : ℝ := 1/((1+2*l)^2*(1+2*(1-t)*l)^2)
lemma dens_01 {l t : ℝ} (hl : 0 ≤ l) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ dens l t ∧ dens l t ≤ 1 := by
  have a : 1 ≤ (1+2*l)^2 := one_le_pow₀ (by linarith)
  have b : 1 ≤ (1+2*(1-t)*l)^2 := one_le_pow₀ (by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hl])
  have c : 1 ≤ (1+2*l)^2*(1+2*(1-t)*l)^2 := by nlinarith
  unfold dens
  exact ⟨by positivity,(div_le_one (by linarith)).2 c⟩
lemma dens_lip {l L : ℝ} (hl : 0 ≤ l) (hL : l ≤ L) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |dens l s-dens l t| ≤ 4*L*|s-t| := by
  have a : 1 ≤ (1+2*l)^2 := one_le_pow₀ (by linarith)
  have b : ∀ {t : ℝ}, t ∈ Set.Icc (0:ℝ) 1 → 1 ≤ 1+2*(1-t)*l := fun ht => by
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hl]
  have id : dens l s-dens l t = 1/(1+2*l)^2*(1/(1+2*(1-s)*l)^2-1/(1+2*(1-t)*l)^2) := by
    unfold dens; simp only [one_div,mul_inv]; ring
  have p : 0 ≤ 1/(1+2*l)^2 := by positivity
  rw [id,abs_mul,abs_of_nonneg p]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by linarith)).2 a)).trans ?_
  refine (inv_sq (b hs) (b ht)).trans ?_
  rw [show 1+2*(1-s)*l-(1+2*(1-t)*l) = -(2*l*(s-t)) by ring,abs_neg,abs_mul,abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_right hL (abs_nonneg (s-t))
  linarith

/-- E[C_{n,k}e^{−λF_n/n}]. -/
noncomputable def cT (n k : ℕ) (l : ℝ) : ℝ := Ex n fun g => (cx n k g:ℝ)*Real.exp (-l*fx n g/n)
lemma cT_01 {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ cT n k l ∧ cT n k l ≤ 4 := by
  refine ⟨Ex_nonneg fun g _ => by positivity,?_⟩
  have a : cT n k l ≤ eC n k := Ex_mono fun g _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
    (Real.exp_le_one_iff.2 (by rw [neg_mul,neg_div,neg_nonpos]; positivity))
  refine a.trans ?_
  have c : (∃ m, n = m+k+3) ∨ n = k+2 ∨ n = k+1 := by
    by_cases h : k+3 ≤ n
    · exact Or.inl ⟨n-k-3,by omega⟩
    · right; omega
  rcases c with ⟨m,rfl⟩ | rfl | rfl
  · exact (mean_C m k).le
  · rw [mean_C2]; norm_num
  · rw [mean_C1]; norm_num

/-- The sum over the splits, before normalization. -/
theorem sum_split {L B K : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, |ψ t| ≤ B) →
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |ψ s-ψ t| ≤ K*|s-t|) →
    ∀ n : ℕ, 2 ≤ n → ∀ l : ℝ, 0 ≤ l → l ≤ L →
    |(∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l)/n-4*∫ t in (0:ℝ)..1, ψ t*dens l t| ≤ C/n := by
  obtain ⟨C,hC,D⟩ := theorem_D hL
  refine ⟨B*(C+16)+4*(K+B*(4*L)),by positivity,fun ψ h1 h2 n hn l l0 l1 => ?_⟩
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have mem : ∀ k ∈ range n, (k:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := fun k hk =>
    ⟨by positivity,(div_le_one np).2 (by exact_mod_cast (mem_range.1 hk).le)⟩
  have R := riemann (f := fun t => ψ t*dens l t) (K := K+B*(4*L)) (fun x hx y hy => by
    have a := h1 x hx
    have b := h2 x hx y hy
    have c := dens_lip l0 l1 hx hy
    have d := dens_01 l0 hy
    calc |ψ x*dens l x-ψ y*dens l y| = |ψ x*(dens l x-dens l y)+(ψ x-ψ y)*dens l y| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ B*(4*L * |x-y|)+K * |x-y| * 1 := by
        rw [abs_mul,abs_mul,abs_of_nonneg d.1]
        exact add_le_add (mul_le_mul a c (abs_nonneg _) hB)
          (mul_le_mul b d.2 d.1 (mul_nonneg hK (abs_nonneg _)))
      _ = _ := by ring) (by omega : 0 < n)
  have T : |∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l-4*∑ k ∈ range n, ψ ((k:ℝ)/n)*dens l ((k:ℝ)/n)| ≤
      B*(C+16) := by
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : ∀ k ∈ range n, |ψ ((k:ℝ)/n)*cT n k l-4*(ψ ((k:ℝ)/n)*dens l ((k:ℝ)/n))| ≤
        B*(C/n+if n < k+3 then 8 else 0) := fun k hk => by
      rw [show ψ ((k:ℝ)/n)*cT n k l-4*(ψ ((k:ℝ)/n)*dens l ((k:ℝ)/n)) =
        ψ ((k:ℝ)/n)*(cT n k l-4*dens l ((k:ℝ)/n)) by ring,abs_mul]
      refine mul_le_mul (h1 _ (mem k hk)) ?_ (abs_nonneg _) hB
      have cn : 0 ≤ C/n := by positivity
      split_ifs with q
      · have a := cT_01 hn (mem_range.1 hk) l0
        have b := dens_01 l0 (mem k hk)
        rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
      · rw [add_zero]; exact D n k (not_lt.1 q) l l0 l1
    refine (sum_le_sum e).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ np.ne']
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : #((range n).filter fun k => n < k+3) ≤ 2 := by
      have s : (range n).filter (fun k => n < k+3) ⊆ {n-2,n-1} := fun k hk => by
        rw [mem_filter,mem_range] at hk
        rw [mem_insert,mem_singleton]; omega
      exact (card_le_card s).trans card_le_two
    have : (#((range n).filter fun k => n < k+3):ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  generalize ∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l = U at *
  generalize ∑ k ∈ range n, ψ ((k:ℝ)/n)*dens l ((k:ℝ)/n) = V at *
  generalize ∫ t in (0:ℝ)..1, ψ t*dens l t = I at *
  have id : U/n-4*I = (U-4*V)/n+4*(V/n-I) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos np,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  have a := div_le_div_of_nonneg_right T np.le
  calc _ ≤ B*(C+16)/n+4*((K+B*(4*L))/n) := by linarith
    _ = _ := by ring

/-- **The pair-tilted law**: the mean of φ(F_n, D), where the pair (g, ordered pair of different fixed
strings) has weight Pr(g)/E F_n(F_n − 1) and D is the depth of the split. -/
noncomputable def tE (n : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ range n, Ex n fun g => (cx n k g:ℝ)*φ (fx n g) k)/Ex n fun g => (fx n g:ℝ)*(fx n g-1)

/-- **Theorem E (pair-tilted law)**, the transform: for |ψ| ≤ B and ψ Lipschitz with constant K on [0,1],
E_tilt[e^{−λF_n/n}ψ(D/n)] = ∫₀¹ψ(t)dt/((1 + 2λ)²(1 + 2(1 − t)λ)²) + O(1/n), 0 ≤ λ ≤ Λ. -/
theorem theorem_E {L B K : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, |ψ t| ≤ B) →
      (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |ψ s-ψ t| ≤ K*|s-t|) →
    ∀ n : ℕ, 2 ≤ n → ∀ l : ℝ, 0 ≤ l → l ≤ L →
    |tE n (fun F k => Real.exp (-l*F/n)*ψ ((k:ℝ)/n))-
      ∫ t in (0:ℝ)..1, ψ t*(1/((1+2*l)^2*(1+2*(1-t)*l)^2))| ≤ C/n := by
  obtain ⟨C,hC,S⟩ := sum_split hL hB hK
  refine ⟨C+10*B,by positivity,fun ψ h1 h2 n hn l l0 l1 => ?_⟩
  have s := S ψ h1 h2 n hn l l0 l1
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have m : Ex n (fun g => (fx n g:ℝ)*(fx n g-1)) = 4*(n:ℝ)-5 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [mean_pairs]; push_cast; ring
  have e : ∑ k ∈ range n, Ex n (fun g => (cx n k g:ℝ)*(Real.exp (-l*fx n g/n)*ψ ((k:ℝ)/n))) =
      ∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l := sum_congr rfl fun k _ => by
    unfold cT; rw [← Ex_mul]; exact Ex_congr fun g _ => by ring
  have Ub : |∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l| ≤ n*(B*4) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul]))
    have a := cT_01 hn (mem_range.1 hk) l0
    rw [abs_mul,abs_of_nonneg a.1]
    exact mul_le_mul (h1 _ ⟨by positivity,(div_le_one np).2 (by exact_mod_cast (mem_range.1 hk).le)⟩)
      a.2 a.1 hB
  unfold tE
  beta_reduce
  rw [e,m]
  change |_/_-∫ t in (0:ℝ)..1, ψ t*dens l t| ≤ _
  generalize ∑ k ∈ range n, ψ ((k:ℝ)/n)*cT n k l = U at *
  generalize ∫ t in (0:ℝ)..1, ψ t*dens l t = I at *
  have d : 0 < 4*(n:ℝ)-5 := by linarith
  have id : U/(4*n-5)-I = (U/n-4*I)/4+U*(5/(4*n*(4*n-5))) := by field_simp; ring
  have dp : 0 < 5/(4*(n:ℝ)*(4*(n:ℝ)-5)) := div_pos (by norm_num) (mul_pos (by linarith) d)
  have w : |U*(5/(4*n*(4*n-5)))| ≤ 10*B/n := by
    rw [abs_mul,abs_of_pos dp]
    refine (mul_le_mul_of_nonneg_right Ub dp.le).trans ?_
    rw [show n*(B*4)*(5/(4*n*(4*n-5))) = 5*B/(4*n-5) by field_simp,div_le_div_iff₀ d np]
    nlinarith
  rw [id]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  have q := div_nonneg hC np.le
  calc _ ≤ C/n+10*B/n := by linarith
    _ = _ := by ring

/-! ### Theorem G -/

/-- **The survivor law**: the mean of φ(F_n) given F_n > 0. -/
noncomputable def sE (n : ℕ) (φ : ℕ → ℝ) : ℝ :=
  Ex n (fun g => if 0 < fx n g then φ (fx n g) else 0)/sv n

lemma sE_q {n : ℕ} (hn : 2 ≤ n) (q : ℝ) : sE n (fun F => q^F) = 1-hh n q/sv n := by
  have p : 0 < sv n := by obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact sv_pos m
  have e : Ex n (fun g => if 0 < fx n g then q^fx n g else 0) = sv n-hh n q := by
    unfold sv hh
    rw [← Ex_sub]
    refine Ex_congr fun g _ => ?_
    rw [wf_zero]
    unfold wf qf
    split_ifs with h
    · ring
    · rw [Nat.eq_zero_of_not_pos h]; simp
  unfold sE
  rw [e,sub_div,div_self p.ne']

/-- **Theorem G (size; survivor law)**: E[e^{−λF_n/n} | F_n > 0] =
1/(1 + 2λ) − (2λ/(1 + 2λ))(log n)/n + O(1/n), uniformly for 0 ≤ λ ≤ Λ and n ≥ 2. -/
theorem theorem_G {L : ℝ} (hL : 0 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ l : ℝ, 0 ≤ l → l ≤ L →
    |sE n (fun F => Real.exp (-l*F/n))-(1/(1+2*l)-2*l/(1+2*l)*(Real.log n/n))| ≤ C/n := by
  obtain ⟨c,C,hC,F⟩ := theorem_F
  refine ⟨48*L+L*(|c|+C)+4*L*((4+16*L)*L),by positivity,fun n hn l l0 l1 => ?_⟩
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  obtain ⟨ε,he⟩ : ∃ ε, ε = l/n := ⟨_,rfl⟩
  have en : ε*n = l := by rw [he]; field_simp
  have p : 0 < sv n := by obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact sv_pos m
  have fe : (fun F : ℕ => Real.exp (-l*F/n)) = fun F => Real.exp (-ε)^F := by
    funext F; rw [← Real.exp_nat_mul,he]; congr 1; ring
  rw [fe,sE_q hn]
  have ln0 := Real.log_natCast_nonneg n
  have ln1 : Real.log n/n ≤ 1 := (div_le_one np).2 ((Real.log_le_sub_one_of_pos np).trans (by linarith))
  have ln2 : 0 ≤ Real.log n/n := by positivity
  have B : 0 < 1+2*l := by linarith
  have id : ∀ x : ℝ, 1-x-(1/(1+2*l)-2*l/(1+2*l)*(Real.log n/n)) =
      2*l*(1+Real.log n/n)/(1+2*l)-x := fun x => by field_simp; ring
  rw [id]
  have M : 0 ≤ 2*l*(1+Real.log n/n)/(1+2*l) ∧ 2*l*(1+Real.log n/n)/(1+2*l) ≤ 2 := by
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ B]; nlinarith
  rcases l0.eq_or_lt with z | lp
  · have : ε = 0 := by rw [he,← z,zero_div]
    have h1 : hh n (Real.exp (-ε)) = 0 := by
      rw [this,neg_zero,Real.exp_zero]
      unfold hh wf qf
      rw [Ex_congr (f' := fun _ => (0:ℝ)) fun g _ => by rw [one_pow,sub_self],Ex_const]
    rw [h1,← z]; norm_num; positivity
  have e0 : 0 < ε := by rw [he]; positivity
  rw [le_div_iff₀ np]
  by_cases big : 1/16 < ε
  · have h0 : 0 ≤ hh n (Real.exp (-ε)) := hh_nonneg (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith)) n
    have h1 : hh n (Real.exp (-ε)) ≤ sv n := Ex_mono fun g _ => by
      rw [wf_zero]
      unfold wf qf
      split_ifs with h
      · linarith [pow_pos (Real.exp_pos (-ε)) (fx n g)]
      · rw [Nat.eq_zero_of_not_pos h]; simp
    have h2 : hh n (Real.exp (-ε))/sv n ≤ 1 := (div_le_one p).2 h1
    have h3 : 0 ≤ hh n (Real.exp (-ε))/sv n := div_nonneg h0 p.le
    have a1 : |2*l*(1+Real.log n/n)/(1+2*l)-hh n (Real.exp (-ε))/sv n| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [M.1,M.2]
    have a2 : (n:ℝ) ≤ 16*L := by nlinarith
    have := mul_le_mul a1 a2 np.le (by norm_num)
    have : 0 ≤ L*(|c|+C)+4*L*((4+16*L)*L) := by positivity
    linarith
  have e1 := not_lt.1 big
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' hn
  have x := x_near (q := Real.exp (-ε)) e0 e1 rfl (L := L) m (le_trans (mul_le_mul_of_nonneg_left
    (by rw [hm]; push_cast; linarith) e0.le) (en.trans_le l1))
  have xg := x_ge (q := Real.exp (-ε)) e0 e1 rfl m
  have hp := hh_pos (q := Real.exp (-ε)) e0 e1 rfl m
  have mn : (m:ℝ)+2 = n := by rw [hm]; push_cast; ring
  rw [mn,← hm,mul_assoc 2,en] at x
  rw [← hm] at xg hp
  have f := F n hn
  have q : hh n (Real.exp (-ε))/sv n = ε*(1/sv n)/(ε/hh n (Real.exp (-ε))) := by field_simp
  rw [q]
  generalize ε/hh n (Real.exp (-ε)) = X at *
  generalize 1/sv n = s at *
  have Xp : 0 < X := by linarith
  have k1 : |2*l*(1+Real.log n/n)-ε*s| ≤ ε*(|c|+C) := by
    have : 2*l*(1+Real.log n/n)-ε*s = ε*(-(s-(2*n+2*Real.log n+c))-c) := by
      rw [← en]; field_simp; ring
    rw [this,abs_mul,abs_of_pos e0]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) e0.le
    rw [abs_neg]
    have := mul_le_mul_of_nonneg_left ln1 hC
    linarith
  have k2 : |1/(1+2*l)-1/X| ≤ (4+16*L)*ε := by
    have : 1/(1+2*l)-1/X = (X-(1+2*l))/((1+2*l)*X) := by field_simp
    rw [this,abs_div,abs_of_pos (show 0 < (1+2*l)*X by positivity)]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans x
  have id2 : 2*l*(1+Real.log n/n)/(1+2*l)-ε*s/X =
      2*l*(1+Real.log n/n)*(1/(1+2*l)-1/X)+(2*l*(1+Real.log n/n)-ε*s)/X := by ring
  have k3 : |2*l*(1+Real.log n/n)/(1+2*l)-ε*s/X| ≤ 4*L*((4+16*L)*ε)+ε*(|c|+C) := by
    rw [id2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*l*(1+Real.log n/n) by positivity)]
      exact mul_le_mul (by nlinarith) k2 (abs_nonneg _) (by positivity)
    · rw [abs_div,abs_of_pos Xp]
      exact (div_le_self (abs_nonneg _) xg).trans k1
  have k4 := mul_le_mul_of_nonneg_right k3 np.le
  have k5 : (4*L*((4+16*L)*ε)+ε*(|c|+C))*n = (4*L*(4+16*L)+(|c|+C))*l := by rw [← en]; ring
  rw [k5] at k4
  have k6 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 4*L*(4+16*L)+(|c|+C) by positivity)
  linarith

/-- The error of the transform is of exact order (log n)/n for λ > 0. -/
theorem G_order {l : ℝ} (hl : 0 < l) : Filter.Tendsto
    (fun n : ℕ => (sE n (fun F => Real.exp (-l*F/n))-1/(1+2*l))/(Real.log n/n)) Filter.atTop
      (nhds (-(2*l/(1+2*l)))) := by
  obtain ⟨C,hC,G⟩ := theorem_G hl.le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t : Filter.Tendsto (fun n : ℕ => C/Real.log n) Filter.atTop (nhds 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.2 ⟨2,fun n hn => ?_⟩) t
  have g := G n hn l hl.le le_rfl
  have n2 : (1:ℝ) < n := by exact_mod_cast hn
  have lp := Real.log_pos n2
  have np : (0:ℝ) < n := by linarith
  generalize sE n (fun F => Real.exp (-l*F/n)) = s at *
  have id : (s-1/(1+2*l))/(Real.log n/n)-(-(2*l/(1+2*l))) =
      (s-(1/(1+2*l)-2*l/(1+2*l)*(Real.log n/n)))/(Real.log n/n) := by
    field_simp; ring
  rw [id,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < Real.log n/n by positivity),
    div_le_iff₀ (by positivity)]
  refine g.trans_eq ?_
  field_simp

/-- **The last claim of Theorem G**: Pr(F_n ≤ εn | F_n > 0) ≤ eε/(2 + ε) + O((log n)/n); in fact the
error is O(1/n). -/
theorem G_small {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    sE n (fun F => if (F:ℝ) ≤ ε*n then 1 else 0) ≤ Real.exp 1*(ε/(2+ε))+C/n := by
  obtain ⟨C,hC,G⟩ := theorem_G (L := 1/ε) (by positivity)
  refine ⟨Real.exp 1*C,by positivity,fun n hn => ?_⟩
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have p : 0 < sv n := by obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact sv_pos m
  have a : sE n (fun F => if (F:ℝ) ≤ ε*n then 1 else 0) ≤
      Real.exp 1*sE n fun F => Real.exp (-(1/ε)*F/n) := by
    unfold sE
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ p.le
    rw [← Ex_mul]
    refine Ex_mono fun g _ => ?_
    by_cases h : 0 < fx n g
    · rw [ite_eq_left h,ite_eq_left h]
      beta_reduce
      split_ifs with q
      · rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : (fx n g:ℝ)/(ε*n) ≤ 1 := (div_le_one (by positivity)).2 q
        have e : 1+-(1/ε)*fx n g/n = 1-(fx n g:ℝ)/(ε*n) := by field_simp; ring
        rw [e]; linarith
      · positivity
    · rw [ite_eq_right h,ite_eq_right h,mul_zero]
  have g := (abs_le.1 (G n hn (1/ε) (by positivity) le_rfl)).2
  have k : 0 ≤ 2*(1/ε)/(1+2*(1/ε))*(Real.log n/n) := by
    have := Real.log_natCast_nonneg n
    positivity
  have e : 1/(1+2*(1/ε)) = ε/(2+ε) := by field_simp; ring
  rw [e] at g
  refine a.trans ((mul_le_mul_of_nonneg_left (show _ ≤ ε/(2+ε)+C/n by linarith)
    (Real.exp_pos 1).le).trans_eq ?_)
  ring

#print axioms theorem_E
#print axioms theorem_G
#print axioms G_order
#print axioms G_small
end Kol.Rg
