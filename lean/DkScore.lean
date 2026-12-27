import DkHell

/-! dekking-law, Theorem 4.1(d): a typical point of Dekking's law, scored by the fork walk. -/
namespace Kol.Dk
open List Kol.CX MeasureTheory Filter Topology
variable {u v w : List Bool} {h n : ℕ}

/-- The centred score of a word of S_h. -/
noncomputable def Y (h : ℕ) (w : List Bool) : ℝ := -Real.log (l w)-Real.log 2-h*(5/3*Real.log 2)

lemma Sh_l_pos (hw : w ∈ Sh h) : 0 < l w := l_pos hw.1

lemma Y_ch (hw : w ∈ Sh h) (i : Fin 3) :
    Y (h+1) (ch h w i) = Y h w+Real.log 2*(![-(2/3),1/3,1/3] : Fin 3 → ℝ) i := by
  have p := Sh_l_pos hw
  have l4 : Real.log (1/4) = -(2*Real.log 2) := by
    rw [one_div,Real.log_inv,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have l2 : Real.log (1/2) = -Real.log 2 := by rw [one_div,Real.log_inv]
  unfold Y
  rw [ch_l hw]
  fin_cases i
  · change -Real.log (l w*(1/2))-_-_ = _+Real.log 2*(-(2/3))
    rw [Real.log_mul p.ne' (by norm_num),l2]; push_cast; ring
  · change -Real.log (l w*(1/4))-_-_ = _+Real.log 2*(1/3)
    rw [Real.log_mul p.ne' (by norm_num),l4]; push_cast; ring
  · change -Real.log (l w*(1/4))-_-_ = _+Real.log 2*(1/3)
    rw [Real.log_mul p.ne' (by norm_num),l4]; push_cast; ring

/-- The k-th moment of the centred score. -/
noncomputable def mom (k h : ℕ) : ℝ := ∑ w ∈ Sf h, m w*Y h w^k

lemma mom_zero (k : ℕ) (hk : k ≠ 0) : mom k 0 = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  have : l w = 1/2 := by
    have q (z : Bool) : l [z] = 1/2 := by
      have := (cel_mass z []).2
      simpa [cel] using this
    rcases mem_zero.1 (mem_Sf.1 hw) with rfl | rfl <;> exact q _
  have y : Y 0 w = 0 := by
    unfold Y; rw [this,one_div,Real.log_inv]; push_cast; ring
  rw [y,zero_pow hk,mul_zero]

lemma mom_step (k h : ℕ) : mom k (h+1) = ∑ w ∈ Sf h, m w*(1/3*((Y h w-2/3*Real.log 2)^k+
    2*(Y h w+1/3*Real.log 2)^k)) := by
  rw [mom,sum_Sf]
  refine Finset.sum_congr rfl fun w hw => ?_
  have q := mem_Sf.1 hw
  have e (i) : m (ch h w i) = m w*(1/3) := by
    rw [ch_m q]; fin_cases i <;> rfl
  simp only [e,Y_ch q,Fin.sum_univ_three]
  have a0 : (![-(2/3),1/3,1/3] : Fin 3 → ℝ) 0 = -(2/3) := rfl
  have a1 : (![-(2/3),1/3,1/3] : Fin 3 → ℝ) 1 = 1/3 := rfl
  have a2 : (![-(2/3),1/3,1/3] : Fin 3 → ℝ) 2 = 1/3 := rfl
  rw [a0,a1,a2,show Y h w+Real.log 2*(-(2/3)) = Y h w-2/3*Real.log 2 by ring,
    show Y h w+Real.log 2*(1/3) = Y h w+1/3*Real.log 2 by ring]
  ring

lemma mom_one (h : ℕ) : mom 1 h = 0 := by
  induction h with
  | zero => exact mom_zero 1 one_ne_zero
  | succ h ih =>
    rw [mom_step,← ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring

lemma mom_two (h : ℕ) : mom 2 h = 2/9*Real.log 2^2*h := by
  induction h with
  | zero => rw [mom_zero 2 two_ne_zero]; simp
  | succ h ih =>
    have : mom 2 (h+1) = mom 2 h+2/9*Real.log 2^2*∑ w ∈ Sf h, m w := by
      rw [mom_step,mom,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this,ih,sum_m]; push_cast; ring

lemma mom_four (h : ℕ) : mom 4 h ≤ Real.log 2^4*h^2 := by
  induction h with
  | zero => rw [mom_zero 4 (by norm_num)]; simp
  | succ h ih =>
    have : mom 4 (h+1) = mom 4 h+4/3*Real.log 2^2*mom 2 h-8/27*Real.log 2^3*mom 1 h+
        2/27*Real.log 2^4*∑ w ∈ Sf h, m w := by
      rw [mom_step]; unfold mom
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this,mom_two,mom_one,sum_m]
    have p : 0 ≤ Real.log 2^4 := by positivity
    have q : 0 ≤ Real.log 2^4*h := by positivity
    push_cast; nlinarith

/-- Almost every point is smooth. -/
lemma ae_smooth : ∀ᵐ x ∂mu1, ∀ n, DB.Smooth (pw x n) := by
  have a : ∀ᵐ x ∂mu1, ∀ w : List Bool, ¬ DB.Smooth w → x ∉ Cy w := by
    refine ae_all_iff.2 fun w => ?_
    by_cases g : DB.Smooth w
    · exact .of_forall fun _ k => absurd g k
    · have : mu1 (Cy w) = 0 := by
        rw [← measureReal_eq_zero_iff,mu1_Cy]; exact m_null g
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx _ using hx
  filter_upwards [a] with x hx n
  by_contra g
  exact hx _ g (by change pw x (pw x n).length = _; rw [pw_length])

/-- The strong law for the score along the words of S_h. -/
theorem score_Sh : ∀ᵐ x ∂mu1, ∀ e > (0:ℝ), ∀ᶠ h : ℕ in atTop, ∀ w ∈ Sh h, x ∈ Cy w →
    |Y h w| ≤ e*h := by
  classical
  have key (N : ℕ) : ∀ᵐ x ∂mu1, ∀ᶠ h : ℕ in atTop, ∀ w ∈ Sh h, x ∈ Cy w →
      |Y h w| ≤ 1/((N:ℝ)+1)*h := by
    set e : ℝ := 1/((N:ℝ)+1)
    have ep : 0 < e := by positivity
    let T (h : ℕ) := (Sf h).filter fun w => e*h < |Y h w|
    have b (h : ℕ) (hh : 1 ≤ h) : mu1.real (⋃ w ∈ T h, Cy w) ≤ Real.log 2^4/e^4*(1/(h:ℝ)^2) := by
      have hp : (0:ℝ) < h := by exact_mod_cast hh
      rw [mu1_union h _ (Finset.filter_subset _ _)]
      have c : (e*h)^4*∑ w ∈ T h, m w ≤ mom 4 h := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun w => m w*Y h w^4) fun w hw => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
            mul_nonneg (m_nonneg w) (by positivity))
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (m_nonneg w)
        rw [← abs_of_nonneg (by positivity : 0 ≤ Y h w^4),abs_pow]
        exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hw).2.le 4
      have d := c.trans (mom_four h)
      rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (e*h)^4)]
      refine d.trans (le_of_eq ?_)
      field_simp
    have z : mu1 (limsup (fun h => ⋃ w ∈ T h, Cy w) atTop) = 0 := by
      refine measure_limsup_atTop_eq_zero ?_
      have s : Summable fun h => mu1.real (⋃ w ∈ T h, Cy w) := by
        have q : Summable fun h : ℕ => Real.log 2^4/e^4*(1/(h:ℝ)^2) :=
          (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
        refine (summable_nat_add_iff 1).1 (.of_nonneg_of_le (fun _ => measureReal_nonneg)
          (fun h => b (h+1) (by omega)) ((summable_nat_add_iff 1).2 q))
      refine ne_of_eq_of_ne (tsum_congr fun n => ?_) s.tsum_ofReal_ne_top
      exact (ofReal_measureReal (measure_ne_top _ _)).symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 z] with x hx
    rw [mem_limsup_iff_frequently_mem,not_frequently] at hx
    filter_upwards [hx] with h hh w hw xw
    by_contra! g
    exact hh (Set.mem_iUnion₂.2 ⟨w,Finset.mem_filter.2 ⟨mem_Sf.2 hw,g⟩,xw⟩)
  filter_upwards [ae_all_iff.2 key] with x hx e he
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt he
  filter_upwards [hx N] with h g w hw xw
  exact (g w hw xw).trans (mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg h))

/-! ### From cells to prefixes -/
lemma l_anti (p : u <+: v) : l v ≤ l u := by
  rw [← lam_Cy,← lam_Cy]; exact measureReal_mono (Cy_sub p) (measure_ne_top _ _)

/-- −log λ of the first n letters. -/
noncomputable def sc (x : ℕ → Bool) (n : ℕ) : ℝ := -Real.log (l (pw x n))

lemma sc_mono {x : ℕ → Bool} (hx : ∀ n, DB.Smooth (pw x n)) {i j : ℕ} (ij : i ≤ j) : sc x i ≤ sc x j :=
  neg_le_neg (Real.log_le_log (l_pos (hx j)) (l_anti (pw_pre x ij)))

/-- The site where the prefix in S_h ends. -/
lemma cell_at {x : ℕ → Bool} (hx : ∀ n, DB.Smooth (pw x n)) (h : ℕ) : ∃ j, pw x j ∈ Sh h ∧
    (∀ n, m (pw x n) ≤ mM h → j ≤ n) ∧ ∀ n, mM h ≤ m (pw x n) → n < j ∨ m (pw x n) = mM h := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((5/3:ℝ)^h*7)
  have g : m (pw x L) ≤ mM h := mass_long (hx L) (by rw [pw_length]; linarith)
  obtain ⟨u,hu,p⟩ := Sh_prefix (hx L) g
  have e : pw x u.length = u := (mem_Cy_iff (by simpa [pw_length] using p.length_le)).2 p
  refine ⟨u.length,by rwa [e],fun n hn => ?_,fun n hn => ?_⟩
  · obtain ⟨v,hv,q⟩ := Sh_prefix (hx n) hn
    have e' : pw x v.length = v := (mem_Cy_iff (by simpa [pw_length] using q.length_le)).2 q
    have : v = u := by
      rcases le_total u.length v.length with k | k
      · exact (Sh_anti hu hv (by rw [← e,← e']; exact pw_pre x k)).symm
      · exact Sh_anti hv hu (by rw [← e,← e']; exact pw_pre x k)
    rw [← this]; simpa [pw_length] using q.length_le
  · by_cases k : n < u.length
    · exact .inl k
    · right
      refine le_antisymm ?_ hn
      rw [← Sh_mass hu]
      refine le_trans ?_ (le_of_eq (congrArg m e))
      exact m_anti (pw_pre x (not_lt.1 k))

/-- The score of the first n letters, bounded through the cells. -/
theorem score_low : ∀ᵐ x ∂mu1, ∀ e > (0:ℝ), ∀ᶠ h : ℕ in atTop, ∀ n, m (pw x n) ≤ mM h →
    (5/3*Real.log 2-e)*h ≤ sc x n := by
  filter_upwards [ae_smooth,score_Sh] with x hx hs e he
  filter_upwards [hs e he] with h g n hn
  obtain ⟨j,a,b,-⟩ := cell_at hx h
  have := (abs_le.1 (g _ a (by change pw x (pw x j).length = _; rw [pw_length]))).1
  have q := sc_mono hx (b n hn)
  have := Real.log_pos one_lt_two
  unfold Y at *; unfold sc at q ⊢; linarith
theorem score_high : ∀ᵐ x ∂mu1, ∀ e > (0:ℝ), ∀ᶠ h : ℕ in atTop, ∀ n, mM h < m (pw x n) →
    sc x n ≤ (5/3*Real.log 2+e)*h := by
  filter_upwards [ae_smooth,score_Sh] with x hx hs e he
  have t : Tendsto (fun h : ℕ => e/2*h) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hs (e/2) (by positivity),t.eventually_ge_atTop (Real.log 2)] with h g k n hn
  obtain ⟨j,a,-,b⟩ := cell_at hx h
  have := (abs_le.1 (g _ a (by change pw x (pw x j).length = _; rw [pw_length]))).2
  have q := sc_mono hx ((b n hn.le).resolve_right hn.ne').le
  unfold Y at *; unfold sc at q ⊢; linarith

lemma tendsto_h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **Theorem 4.1(d)**: a.s. the ratio is eventually between 2.261 and 4.016. -/
theorem score_band : ∀ᵐ x ∂mu1, ∀ᶠ n : ℕ in atTop,
    2261/1000 ≤ sc x n/Real.log n ∧ sc x n/Real.log n ≤ 4016/1000 := by
  have ⟨c,d⟩ := log53
  have ⟨c',d'⟩ := log43
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  filter_upwards [ae_smooth,score_low,score_high] with x hx lo hi
  have L := tendsto_h
  have t1 : Tendsto (fun n : ℕ => ⌊(Real.log n-Real.log 7)/Real.log (5/3)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_atTop_add_const_right _ _ L).atTop_div_const (by linarith))
  have t2 : Tendsto (fun n : ℕ => ⌈Real.log n/Real.log (4/3)⌉₊+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp
      (tendsto_nat_ceil_atTop.comp (L.atTop_div_const (by linarith)))
  filter_upwards [t1.eventually (lo (1/100000) (by norm_num)),t2.eventually (hi (1/100000) (by norm_num)),
    L.eventually_ge_atTop (10^6),eventually_ge_atTop 7] with n a b g n7
  have n0 : (7:ℝ) ≤ n := by exact_mod_cast n7
  have l7 : Real.log 7 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1^2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have gp : 0 < Real.log n := by linarith
  constructor
  · have u : 0 ≤ (Real.log n-Real.log 7)/Real.log (5/3) := div_nonneg (by linarith) (by linarith)
    have v := Nat.floor_le u
    have w := (Nat.lt_floor_add_one ((Real.log n-Real.log 7)/Real.log (5/3))).le
    set H := ⌊(Real.log n-Real.log 7)/Real.log (5/3)⌋₊
    have k : (5/3:ℝ)^H*7 < n+7 := by
      have : (5/3:ℝ)^H ≤ n/7 := by
        rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
          Real.log_div (x := (n:ℝ)) (y := 7) (by linarith) (by norm_num),← le_div_iff₀ (by linarith)]
        exact v
      linarith
    have q := a n (mass_long (hx n) (by rwa [pw_length]))
    rw [div_le_iff₀ (by linarith)] at w
    have w' : Real.log n-2 ≤ ((H:ℝ)+1)*(510826/1000000) :=
      (by linarith : _ ≤ _).trans (w.trans (mul_le_mul_of_nonneg_left d.le (by positivity)))
    rw [le_div_iff₀ gp]
    have h0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
    have : 115523/100000*(H:ℝ) ≤ (5/3*Real.log 2-1/100000)*H :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith
  · have w := (Nat.ceil_lt_add_one (div_nonneg gp.le (by linarith : 0 ≤ Real.log (4/3)))).le
    have v := Nat.le_ceil (Real.log n/Real.log (4/3))
    set H := ⌈Real.log n/Real.log (4/3)⌉₊
    have k : (n:ℝ) ≤ (4/3)^H := by
      rw [← Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow,← div_le_iff₀ (by linarith)]
      exact v
    obtain ⟨j,r,-,-⟩ := cell_at hx (H+2)
    have s := long_mass r.1 (Sh_mass r)
    rw [pw_length] at s
    have nj : n < j := by exact_mod_cast (by linarith : (n:ℝ) < j)
    have q := b n (r.2.2 _ (pw_pre x nj.le) fun e => by
      have := congrArg List.length e; simp only [pw_length] at this; omega)
    have w' : ((H:ℝ)-1)*(287682/1000000) ≤ Real.log n := by
      have h1 : 1 ≤ (H:ℝ) := by
        have : 0 < H := Nat.ceil_pos.2 (div_pos gp (by linarith))
        exact_mod_cast this
      have : (H:ℝ)-1 ≤ Real.log n/Real.log (4/3) := by linarith
      rw [le_div_iff₀ (by linarith)] at this
      exact (mul_le_mul_of_nonneg_left c'.le (by linarith)).trans this
    rw [div_le_iff₀ gp]
    have h0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
    have : (5/3*Real.log 2+1/100000)*((H:ℝ)+2) ≤ 1155256/1000000*((H:ℝ)+2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    push_cast at q
    linarith

end Kol.Dk
#print axioms Kol.Dk.score_band
#print axioms Kol.Dk.score_low
#print axioms Kol.Dk.score_high
