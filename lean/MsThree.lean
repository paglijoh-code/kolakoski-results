import MsOne

/-! structure/mean-square-gaps, Theorem 3: under (C) and with m ≠ 0, finitely many types, the exact
order of A_h, and a linear number of words. -/
namespace Kol.Tr
open Filter Topology Kol.Hist
variable {a b h i j n w x y H N : ℕ} {u v W : ℕ × ℕ} {m : ℝ}

/-- **Theorem 3(a)**, stated with n = j + h. -/
theorem three_a (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) : FF := fun ε hε => by
  obtain ⟨H,h1,h2⟩ := pick_height hm m0 gt2 hε
  have dp : 0 < |m|/4 := by have := abs_pos.2 m0; linarith
  refine ⟨_,good_finite H m,fun j i => good_of H m0 h1 i (le_trans ?_ h2)⟩
  have := thm_one hC (show j ≤ j+i by omega) H dp
  rwa [Nat.add_sub_cancel_left] at this

/-! ### Fixed vertices -/

lemma shift_sum (hD : DD) (w : ℕ) : Summable fun h => |M (h+w)-M h| := by
  induction w with
  | zero => simp
  | succ w ih =>
    have := (summable_nat_add_iff w).2 (sqrt_summable hD)
    refine (this.add ih).of_nonneg_of_le (fun _ => abs_nonneg _) fun h => ?_
    have a := root_gap (h+w)
    have b := abs_add_le (M (h+w+1)-M (h+w)) (M (h+w)-M h)
    rw [sub_add_sub_cancel] at b
    rw [← Nat.add_assoc]
    linarith

lemma fix_sum (hD : DD) (w : ℕ) : ∀ v ∈ row w, Summable fun h => |F h v-M (h+w)| := by
  induction w with
  | zero =>
    intro v hv
    rw [Finset.mem_singleton.1 (show v ∈ ({root} : Finset (ℕ × ℕ)) from hv)]
    refine summable_zero.congr fun h => ?_
    rw [Nat.add_zero,M,sub_self,abs_zero]
  | succ w ih =>
    intro v hv
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.1 (show v ∈ (row w).biUnion kids from hv)
    have a := (summable_nat_add_iff 1).2 (ih u hu)
    have b := (sqrt_summable hD).mul_left (√(A (w+1)))
    refine (b.add a).of_nonneg_of_le (fun _ => abs_nonneg _) fun h => ?_
    have c := (kid_step (row_pc hu) hv h).trans (gp_fixed hu h)
    have e := abs_add_le (F h v-F (h+1) u) (F (h+1) u-M (h+1+w))
    rw [sub_add_sub_cancel] at e
    rw [show h+(w+1) = h+1+w by omega]
    linarith

lemma log_near {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) : |Real.log x-Real.log y| ≤ |x-y| := by
  have key : ∀ {x y : ℝ}, 2 ≤ x → 2 ≤ y → Real.log x-Real.log y ≤ |x-y| := fun {x y} hx hy => by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
    rw [div_sub_one (by linarith),div_le_iff₀ (by linarith)]
    have := le_abs_self (x-y)
    have := abs_nonneg (x-y)
    nlinarith
  refine abs_le.2 ⟨?_,key hx hy⟩
  have := key hy hx
  rw [abs_sub_comm] at this
  linarith

/-- ρ(V) exists. -/
theorem rho_exists (hD : DD) (hv : v ∈ row w) : ∃ r : ℝ, 0 < r ∧
    Tendsto (fun h => L h v/A h) atTop (𝓝 r) := by
  have pv := row_pc hv
  have l0 := fun h => L_pos pv h
  have a0 := fun h => A_pos h
  have st : ∀ h, dist (Real.log (L h v/A h)) (Real.log (L (h+1) v/A (h+1))) ≤
      |F h v-M (h+w)|+|M (h+w)-M h| := fun h => by
    have f1 := (abs_le.1 (F_abs pv h)).1
    have f2 := (abs_le.1 (M_abs h)).1
    have g : A (h+1) = A h*(3+M h)/2 := L_growth root_pc h
    have l1 := l0 h
    have a1 := a0 h
    have e : L (h+1) v/A (h+1) = L h v/A h*((3+F h v)/(3+M h)) := by
      have : 3+M h ≠ 0 := by linarith
      rw [L_growth pv,g]; field_simp
    rw [dist_comm,Real.dist_eq,e,Real.log_mul (by positivity) (div_pos (by linarith) (by linarith)).ne',
      add_sub_cancel_left,Real.log_div (by linarith) (by linarith)]
    refine (log_near (by linarith) (by linarith)).trans ?_
    have := abs_add_le (F h v-M (h+w)) (M (h+w)-M h)
    rwa [sub_add_sub_cancel,show F h v-M h = 3+F h v-(3+M h) by ring] at this
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ st ((fix_sum hD w v hv).add (shift_sum hD w)))
  refine ⟨Real.exp r,Real.exp_pos r,((Real.continuous_exp.tendsto r).comp hr).congr fun h => ?_⟩
  exact Real.exp_log (div_pos (by linarith [l0 h]) (by linarith [a0 h]))

/-- ρ as a function of the type. -/
theorem rho_type (hD : DD) : ∃ ρ : Ty → ℝ, ∀ w, ∀ v ∈ row w, 0 < ρ (ty v) ∧
    Tendsto (fun h => L h v/A h) atTop (𝓝 (ρ (ty v))) := by
  classical
  have : ∀ t : Ty, ∃ r : ℝ, ∀ w, ∀ v ∈ row w, ty v = t → 0 < r ∧
      Tendsto (fun h => L h v/A h) atTop (𝓝 r) := fun t => by
    by_cases c : ∃ w, ∃ v ∈ row w, ty v = t
    · obtain ⟨w,v,hv,e⟩ := c
      obtain ⟨r,r0,hr⟩ := rho_exists hD hv
      refine ⟨r,fun w' v' hv' e' => ⟨r0,hr.congr fun h => ?_⟩⟩
      rw [ty_L (row_pc hv) (row_pc hv') (e.trans e'.symm)]
    · exact ⟨0,fun w v hv e => (c ⟨w,v,hv,e⟩).elim⟩
  choose ρ hρ using this
  exact ⟨ρ,fun w v hv => hρ _ w v hv rfl⟩

/-- On a finite set of types the convergence is uniform. -/
lemma rho_unif {ρ : Ty → ℝ} (hρ : ∀ w, ∀ v ∈ row w, 0 < ρ (ty v) ∧
    Tendsto (fun h => L h v/A h) atTop (𝓝 (ρ (ty v)))) {T : Set Ty} (hT : T.Finite) {η : ℝ} (h0 : 0 < η) :
    ∀ᶠ h in atTop, ∀ w, ∀ v ∈ row w, ty v ∈ T → |L h v/A h-ρ (ty v)| ≤ η*ρ (ty v) := by
  have : ∀ t ∈ T, ∀ᶠ h in atTop, ∀ w, ∀ v ∈ row w, ty v = t → |L h v/A h-ρ (ty v)| ≤ η*ρ (ty v) := by
    intro t _
    by_cases c : ∃ w, ∃ v ∈ row w, ty v = t
    · obtain ⟨w,v,hv,e⟩ := c
      obtain ⟨r0,hr⟩ := hρ w v hv
      obtain ⟨H,hH⟩ := Metric.tendsto_atTop.1 hr (η*ρ (ty v)) (by positivity)
      filter_upwards [eventually_ge_atTop H] with h hh w' v' hv' e'
      rw [ty_L (row_pc hv') (row_pc hv) (e'.trans e.symm),e'.trans e.symm]
      exact (hH h hh).le
    · exact Filter.univ_mem' fun h w v hv e => (c ⟨w,v,hv,e⟩).elim
  filter_upwards [(Set.Finite.eventually_all hT).2 this] with h g w v hv tv
  exact g _ tv w v hv rfl

lemma ratio_lim (hm : Tendsto M atTop (𝓝 m)) (w : ℕ) :
    Tendsto (fun h => A (h+w)/A h) atTop (𝓝 (((3+m)/2)^w)) := by
  induction w with
  | zero =>
    rw [pow_zero]
    exact tendsto_const_nhds.congr fun h => (div_self (zero_lt_one.trans_le (A_pos h)).ne').symm
  | succ w ih =>
    have a : Tendsto (fun h => (3+M (h+w))/2) atTop (𝓝 ((3+m)/2)) :=
      ((hm.comp (tendsto_add_atTop_nat w)).const_add 3).div_const 2
    rw [pow_succ]
    refine (ih.mul a).congr fun h => ?_
    have g : A (h+w+1) = A (h+w)*(3+M (h+w))/2 := L_growth root_pc (h+w)
    rw [← Nat.add_assoc,g]; ring

lemma lam_ge (hm : Tendsto M atTop (𝓝 m)) : 4/3 ≤ (3+m)/2 := by
  have := ratio_lim hm 1
  rw [pow_one] at this
  refine ge_of_tendsto' this fun h => ?_
  rw [le_div_iff₀ (by linarith [A_pos h])]
  exact A_four h

/-- The two-sided bound, uniform in w. -/
lemma growth_two (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1) :
    ∀ᶠ h in atTop, ∀ w, (1-δ)^2*(A h*((3+m)/2)^w) ≤ A (h+w) ∧
      (1-δ)*A (h+w) ≤ (1+δ)*(A h*((3+m)/2)^w) := by
  classical
  obtain ⟨T,fin,hT⟩ := three_a hC hm m0 δ d0
  obtain ⟨ρ,hρ⟩ := rho_type hC.dd
  filter_upwards [rho_unif hρ fin d0] with h hh w
  have carry : ∀ h, (1-δ)*A (h+w) ≤ ∑ v ∈ row w with ty v ∈ T, L h v := fun h => by
    have a := hT w h
    unfold Pr q at a
    rw [← Finset.sum_div,Nat.add_comm w h,le_div_iff₀ (by linarith [A_pos (h+w)])] at a
    refine a.trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)
    ext v; simp
  have le : ∀ h, ∑ v ∈ row w with ty v ∈ T, L h v ≤ A (h+w) := fun h => by
    rw [Nat.add_comm,← L_row]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ => by
      linarith [L_pos (row_pc hv) h]
  have lim : Tendsto (fun h => (∑ v ∈ row w with ty v ∈ T, L h v)/A h) atTop
      (𝓝 (∑ v ∈ row w with ty v ∈ T, ρ (ty v))) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum _ fun v hv => (hρ w v (Finset.mem_filter.1 hv).1).2
  have r1 : ∑ v ∈ row w with ty v ∈ T, ρ (ty v) ≤ ((3+m)/2)^w :=
    le_of_tendsto_of_tendsto' lim (ratio_lim hm w) fun h =>
      div_le_div_of_nonneg_right (le h) (by linarith [A_pos h])
  have r2 : (1-δ)*((3+m)/2)^w ≤ ∑ v ∈ row w with ty v ∈ T, ρ (ty v) :=
    le_of_tendsto_of_tendsto' ((ratio_lim hm w).const_mul (1-δ)) lim fun h => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (carry h) (by linarith [A_pos h])
  have a0 := A_pos h
  have s1 : ∑ v ∈ row w with ty v ∈ T, L h v ≤ (1+δ)*A h*∑ v ∈ row w with ty v ∈ T, ρ (ty v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have := (abs_le.1 (hh w v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2)).2
    have : L h v/A h ≤ (1+δ)*ρ (ty v) := by linarith
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have s2 : (1-δ)*A h*∑ v ∈ row w with ty v ∈ T, ρ (ty v) ≤ ∑ v ∈ row w with ty v ∈ T, L h v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have := (abs_le.1 (hh w v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2)).1
    have : (1-δ)*ρ (ty v) ≤ L h v/A h := by linarith
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  constructor
  · have := mul_le_mul_of_nonneg_left r2 (show 0 ≤ (1-δ)*A h by nlinarith)
    calc _ = (1-δ)*A h*((1-δ)*((3+m)/2)^w) := by ring
      _ ≤ _ := this.trans (s2.trans (le h))
  · have := mul_le_mul_of_nonneg_left r1 (show 0 ≤ (1+δ)*A h by nlinarith)
    calc _ ≤ _ := (carry h).trans (s1.trans this)
      _ = _ := by ring

/-- **Theorem 3(b).** -/
theorem three_b (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun h => A h/((3+m)/2)^h) atTop (𝓝 c) := by
  have l0 : 0 < (3+m)/2 := by linarith [lam_ge hm]
  set lam := (3+m)/2 with hl
  let f : ℕ → ℝ := fun h => A h/lam^h
  have f0 : ∀ h, 0 < f h := fun h => div_pos (by linarith [A_pos h]) (by positivity)
  have two : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ H, ∀ h ≥ H, ∀ w, (1-δ)^2*f h ≤ f (h+w) ∧
      (1-δ)*f (h+w) ≤ (1+δ)*f h := fun δ d0 d1 => by
    obtain ⟨H,hH⟩ := eventually_atTop.1 (growth_two hC hm m0 d0 d1)
    refine ⟨H,fun h hh w => ?_⟩
    obtain ⟨a,b⟩ := hH h hh w
    have p : 0 < lam^(h+w) := by positivity
    have e : f h = A h*lam^w/lam^(h+w) := by
      simp only [f]; rw [pow_add]; field_simp
    rw [e]
    change _ ≤ A (h+w)/_ ∧ _*(A (h+w)/_) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right a p.le,div_le_div_of_nonneg_right b p.le⟩
  obtain ⟨H0,h0⟩ := two (1/2) (by norm_num) (by norm_num)
  have up : ∀ h ≥ H0, f h ≤ 3*f H0 := fun h hh => by
    have := (h0 H0 le_rfl (h-H0)).2
    rw [Nat.add_sub_cancel' hh] at this; linarith
  have lo : ∀ h ≥ H0, f H0/4 ≤ f h := fun h hh => by
    have := (h0 H0 le_rfl (h-H0)).1
    rw [Nat.add_sub_cancel' hh] at this; linarith
  have cs : CauchySeq f := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have q := f0 H0
    set δ := min (1/2) (ε/(24*f H0)) with hδ
    have d0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have d1 : δ ≤ 1/2 := min_le_left _ _
    have d2 : δ*(24*f H0) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    obtain ⟨H,hH⟩ := two δ d0 (by linarith)
    refine ⟨max H H0,fun h hh => ?_⟩
    obtain ⟨a,b⟩ := hH (max H H0) (le_max_left _ _) (h-max H H0)
    rw [Nat.add_sub_cancel' hh] at a b
    have c := up (max H H0) (le_max_right _ _)
    have g := f0 (max H H0)
    generalize f (max H H0) = z at a b c g
    have z1 : δ*z ≤ δ*(3*f H0) := mul_le_mul_of_nonneg_left c d0.le
    have z2 : 0 < δ*z := by positivity
    rw [Real.dist_eq,abs_lt]
    constructor
    · nlinarith [sq_nonneg δ]
    · by_contra no
      have no := not_lt.1 no
      have : (1-δ)*(z+ε) ≤ (1+δ)*z := (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans b
      nlinarith
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨c,?_,hc⟩
  have := ge_of_tendsto hc ((eventually_ge_atTop H0).mono lo)
  linarith [f0 H0]

/-- Theorem 3(b) as a bound for all levels. -/
lemma order_all (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h, c*((3+m)/2)^h ≤ A h ∧ A h ≤ C*((3+m)/2)^h := by
  have l0 : 0 < (3+m)/2 := by linarith [lam_ge hm]
  obtain ⟨c,c0,hc⟩ := three_b hC hm m0
  obtain ⟨B,hB⟩ := hc.bddAbove_range
  have hc' := hc.inv₀ c0.ne'
  obtain ⟨B',hB'⟩ := hc'.bddAbove_range
  have p : ∀ h, 0 < A h/((3+m)/2)^h := fun h => div_pos (by linarith [A_pos h]) (by positivity)
  have b0 : 0 < B := (p 0).trans_le (hB ⟨0,rfl⟩)
  have b0' : 0 < B' := (inv_pos.2 (p 0)).trans_le (hB' ⟨0,rfl⟩)
  refine ⟨B'⁻¹,B,inv_pos.2 b0',b0,fun h => ⟨?_,?_⟩⟩
  · rw [← le_div_iff₀ (by positivity)]
    exact inv_le_of_inv_le₀ (p h) (hB' ⟨h,rfl⟩)
  · rw [← div_le_iff₀ (by positivity)]
    exact hB ⟨h,rfl⟩

/-! ### (c) -/

/-- The word K(x, x+n] occurs in K₁…K_B. -/
def Early (B : ℝ) (n x : ℕ) : Prop := ∃ y : ℕ, ((y+n:ℕ):ℝ) ≤ B ∧ seg y (y+n) = seg x (x+n)

lemma row_size (j : ℕ) : ((row j).card:ℝ) ≤ A j := by
  have a := L_row j 0
  rw [Nat.add_zero] at a
  rw [← a,Finset.card_eq_sum_ones,Nat.cast_sum]
  exact Finset.sum_le_sum fun v hv => by rw [Nat.cast_one]; exact L_pos (row_pc hv) 0

open Classical in
/-- **Theorem 3(c).** -/
theorem three_c (hC : CC) (hm : Tendsto M atTop (𝓝 m)) (m0 : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
      (((Finset.range N).filter fun x => ¬ Early (C*n) n x).card:ℝ) ≤ ε*N := by
  obtain ⟨T,fin,hT⟩ := three_a hC hm m0 (ε/4) (by linarith)
  obtain ⟨c,C,c0,C0,hA⟩ := order_all hC hm m0
  have l1 := lam_ge hm
  have l2 : (3+m)/2 ≤ 2 := by
    have := le_of_tendsto' hm fun h => (abs_le.1 (M_abs h)).2
    linarith
  set lam := (3+m)/2 with hl
  -- a row by which all types of T that occur have occurred
  obtain ⟨J,hJ⟩ : ∃ J, ∀ w, ∀ v ∈ row w, ty v ∈ T → ∃ j ≤ J, ∃ u ∈ row j, ty u = ty v := by
    have : ∀ t : Ty, ∃ j, (∃ w, ∃ v ∈ row w, ty v = t) → ∃ u ∈ row j, ty u = t := fun t => by
      by_cases c : ∃ w, ∃ v ∈ row w, ty v = t
      · obtain ⟨w,h⟩ := c; exact ⟨w,fun _ => h⟩
      · exact ⟨0,fun h => (c h).elim⟩
    choose g hg using this
    exact ⟨fin.toFinset.sup g,fun w v hv tv => ⟨g (ty v),
      Finset.le_sup (fin.mem_toFinset.2 tv),hg _ ⟨w,v,hv,rfl⟩⟩⟩
  set Q := max 1 (4*C/(c*ε)) with hQ
  have Q1 : 1 ≤ Q := le_max_left _ _
  have Q2 : 4*C ≤ Q*(c*ε) := by
    rw [← div_le_iff₀ (by positivity)]; exact le_max_right _ _
  set B := 1+2^J*(C*(2*Q)) with hB
  have B0 : 1 ≤ B := by have : 0 ≤ 2^J*(C*(2*Q)) := by positivity
                        linarith
  refine ⟨B+1,by linarith,fun n N hn hN => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  -- the height h
  obtain ⟨h,h1,h2⟩ : ∃ h, Q*n ≤ lam^h ∧ lam^h ≤ 2*Q*n := by
    have ex : ∃ h, Q*n ≤ lam^h := by
      obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (Q*n) (show 1 < lam by linarith)
      exact ⟨h,hh.le⟩
    have g := Nat.find_spec ex
    have l := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
    generalize Nat.find ex = h at g l
    refine ⟨h,g,?_⟩
    rcases h with _ | h
    · rw [pow_zero]; nlinarith
    · have := not_le.1 (l h (Nat.lt_succ_self h))
      have p : 0 < lam^h := by positivity
      rw [pow_succ]; nlinarith
  have Ah : A h ≤ C*(2*Q)*n := by
    have := mul_le_mul_of_nonneg_left h2 C0.le
    linarith [(hA h).2]
  have big : ∀ j ≤ J, ((Kol.Tr.N (j+h):ℕ):ℝ) ≤ B*n := fun j hj => by
    have e := A_eq (j+h)
    have a := A_two j h
    have b : (2:ℝ)^j ≤ 2^J := pow_le_pow_right₀ (by norm_num) hj
    have a0 := A_pos h
    have a1 := mul_le_mul_of_nonneg_right b (show 0 ≤ A h by linarith)
    have a2 := mul_le_mul_of_nonneg_left Ah (show (0:ℝ) ≤ 2^J by positivity)
    rw [Nat.add_comm h j] at a
    rw [hB]
    have : (1+2^J*(C*(2*Q)))*n = n+2^J*(C*(2*Q)*n) := by ring
    rw [this]; linarith
  obtain ⟨S,s1,s2⟩ : ∃ S, (N:ℝ) ≤ A S ∧ A S ≤ 2*N := by
    have ex := A_unbounded (N:ℝ)
    have g := Nat.find_spec ex
    have l := fun i (hi : i < Nat.find ex) => Nat.find_min ex hi
    generalize Nat.find ex = S at g l
    refine ⟨S,g,?_⟩
    rcases S with _ | S
    · rw [A_zero]; linarith
    · have := not_le.1 (l S (Nat.lt_succ_self S))
      have := A_double S
      linarith
  rcases lt_or_ge S h with sh | sh
  · -- everything lies near the start
    have : ((Finset.range N).filter fun x => ¬ Early ((B+1)*n) n x) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x hx no => no ⟨x,?_,rfl⟩
      have x1 : (x:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hx).le
      have x2 := A_mono sh.le
      have x3 : C*(2*Q)*n ≤ B*n := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
        have : C*(2*Q) ≤ 2^J*(C*(2*Q)) := le_mul_of_one_le_left (by positivity) this
        rw [hB]; linarith
      push_cast; linarith
    rw [this,Finset.card_empty,Nat.cast_zero]
    positivity
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' sh
    let bad : ℕ × ℕ → Finset ℕ := fun v => if ty v ∈ T then Finset.Ico (P^[h] v.2-n) (P^[h] v.2)
      else Finset.Ico (P^[h] v.1) (P^[h] v.2)
    have sub : ((Finset.range N).filter fun x => ¬ Early ((B+1)*n) n x) ⊆ (row w).biUnion bad := by
      intro x hx
      obtain ⟨xN,no⟩ := Finset.mem_filter.1 hx
      have xN := Finset.mem_range.1 xN
      have x1 : 1 ≤ x := by
        by_contra c
        refine no ⟨0,?_,by rw [show x = 0 by omega]⟩
        rw [Nat.zero_add]; nlinarith
      have x2 : x < P^[w+h] root.2 := by
        have e := A_eq (w+h)
        have : (N:ℝ)+1 ≤ Kol.Tr.N (w+h) := by linarith
        have : N+1 ≤ Kol.Tr.N (w+h) := by exact_mod_cast this
        change x < Kol.Tr.N (w+h); omega
      obtain ⟨u,hu,u1,u2⟩ := desc_cover (h := w+h) (v := root) (s := x) (by
        change P^[w+h] 1 ≤ x; rwa [it_one]) x2
      obtain ⟨v,hv,hu⟩ := Finset.mem_biUnion.1 (show u ∈ (row w).biUnion (desc h) by rwa [← row_add])
      have pv := row_pc hv
      obtain ⟨-,v1,v2⟩ := desc_pc pv hu
      refine Finset.mem_biUnion.2 ⟨v,hv,?_⟩
      by_cases tv : ty v ∈ T
      · have e : bad v = Finset.Ico (P^[h] v.2-n) (P^[h] v.2) := ite_eq_left tv
        rw [e]
        refine Finset.mem_Ico.2 ⟨?_,by omega⟩
        by_contra c
        obtain ⟨j,hj,z,hz,ez⟩ := hJ w v hv tv
        obtain ⟨M,m1,m2,g,-⟩ := frame (row_pc hz) pv ez h
        refine no ⟨P^[h] z.1+(x-P^[h] v.1),?_,?_⟩
        · have q := (it_le h).2 (desc_pc root_pc hz).2.2
          rw [it_add] at q
          have q : P^[h] z.2 ≤ Kol.Tr.N (j+h) := q
          have : P^[h] z.1+(x-P^[h] v.1)+n ≤ Kol.Tr.N (j+h) := by omega
          have : ((P^[h] z.1+(x-P^[h] v.1)+n:ℕ):ℝ) ≤ Kol.Tr.N (j+h) := by exact_mod_cast this
          have := big j hj
          linarith
        · refine Fr.win_iff.2 fun i hi => ?_
          have := Fr.win_iff.1 g (x-P^[h] v.1+i) (by omega)
          rw [← Nat.add_assoc,show P^[h] v.1+(x-P^[h] v.1+i) = x+i by omega] at this
          exact this
      · have e : bad v = Finset.Ico (P^[h] v.1) (P^[h] v.2) := ite_eq_right tv
        rw [e]
        exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
    have each : ∀ v ∈ row w, ((bad v).card:ℝ) ≤ (if ty v ∈ T then 0 else L h v)+n := fun v hv => by
      by_cases tv : ty v ∈ T
      · have e : bad v = Finset.Ico (P^[h] v.2-n) (P^[h] v.2) := ite_eq_left tv
        rw [e,ite_eq_left tv,Nat.card_Ico,zero_add]
        exact_mod_cast (show P^[h] v.2-(P^[h] v.2-n) ≤ n by omega)
      · have e : bad v = Finset.Ico (P^[h] v.1) (P^[h] v.2) := ite_eq_right tv
        rw [e,ite_eq_right tv,Nat.card_Ico,Nat.cast_sub ((it_le h).2 (row_pc hv).lt.le)]
        change L h v ≤ _
        linarith
    have out : ∑ v ∈ row w, (if ty v ∈ T then 0 else L h v) ≤ ε/4*A (w+h) := by
      have a := hT w h
      have b := Pr_compl w h {v | ty v ∈ T}
      have c : Pr w h {v | ty v ∈ T}ᶜ ≤ ε/4 := by linarith
      unfold Pr q at c
      rw [← Finset.sum_div,div_le_iff₀ (by linarith [A_pos (w+h)])] at c
      refine le_trans (le_of_eq ?_) c
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases tv : ty v ∈ T <;> simp [tv]
    have edge : (row w).card*(n:ℝ) ≤ ε/4*A (w+h) := by
      have a1 := row_size w
      have a2 := (hA w).2
      have a3 := (hA (w+h)).1
      have aw := A_pos w
      have p : 0 < lam^w := by positivity
      have b1 : A w*n*Q ≤ C*lam^(w+h) := by
        rw [pow_add]
        calc A w*n*Q = A w*(Q*n) := by ring
          _ ≤ (C*lam^w)*lam^h := mul_le_mul a2 h1 (by positivity) (by positivity)
          _ = _ := by ring
      have b2 : A w*n*Q*c ≤ C*A (w+h) := by
        calc A w*n*Q*c ≤ C*lam^(w+h)*c := mul_le_mul_of_nonneg_right b1 c0.le
          _ = C*(c*lam^(w+h)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left a3 C0.le
      have b3 : A w*n*(4*C) ≤ ε*(C*A (w+h)) := by
        calc A w*n*(4*C) ≤ A w*n*(Q*(c*ε)) := mul_le_mul_of_nonneg_left Q2 (by positivity)
          _ = ε*(A w*n*Q*c) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left b2 hε.le
      have b4 : A w*n ≤ ε/4*A (w+h) := by
        refine le_of_mul_le_mul_right ?_ (show 0 < 4*C by positivity)
        refine b3.trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right a1 (by linarith)).trans b4
    calc (((Finset.range N).filter fun x => ¬ Early ((B+1)*n) n x).card:ℝ)
        ≤ ((row w).biUnion bad).card := by exact_mod_cast Finset.card_le_card sub
      _ ≤ ∑ v ∈ row w, ((bad v).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ v ∈ row w, ((if ty v ∈ T then 0 else L h v)+n) := Finset.sum_le_sum each
      _ ≤ ε/2*A (w+h) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; linarith
      _ ≤ ε*N := by nlinarith

end Kol.Tr
