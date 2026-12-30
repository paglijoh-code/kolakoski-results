import KcWin
import KcFreq

/-! `results/measures/keane-criteria`, Theorem 2: the finite-table criterion for ergodicity. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG MeasureTheory Filter Topology
open Kol.Es (LS mem_LS)
open Finset (range)
open scoped ENNReal
variable {a k m n j : ℕ} {u w y : List Bool} {A : Set (ℤ → Bool)} {f : List Bool → ℝ} {c α : ℝ}

/-- The indicator of a word. -/
def one (w u : List Bool) : ℝ := if u = w then 1 else 0

lemma one_Bd (w : List Bool) (a : ℕ) : Bd a 1 (one w) := fun u _ => by
  unfold one; split_ifs <;> simp

lemma sum_cy (A : Set (ℤ → Bool)) (a : ℕ) : ∑ u ∈ LS a, nu.real (A ∩ cy u) = nu.real A := by
  have h := sum_measureReal_preimage_singleton (μ := nu.restrict A) (LS a) (f := fun x => wd x 0 a)
    fun y _ => measurableSet_wd 0 a (· = y)
  have e : (fun x : ℤ → Bool => wd x 0 a) ⁻¹' (LS a : Set (List Bool)) = Set.univ := by
    ext x; simp [mem_LS]
  rw [e,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u hu => ?_
  have e2 : (fun x : ℤ → Bool => wd x 0 a) ⁻¹' {u} = cy u := by
    ext x; change wd x 0 a = u ↔ wd x 0 u.length = u; rw [mem_LS.1 hu]
  rw [e2,measureReal_restrict_apply (meas_cy u),Set.inter_comm]

/-- The letters of the tile at an offset. -/
lemma tile_cut {x : ℤ → Bool} (hx : x ∈ Xs) (h : x ∈ Of n y j) (hj : j+a ≤ Lty y) :
    wd x 0 a = ((Wty y).drop j).take a := by
  have hk : kz n x = y := h.1
  have ht : tl n x = -(j:ℤ) := h.2
  have q := wd_tile n hx
  rw [ln_int n hx,hk,ht,Int.toNat_natCast] at q
  have s : wd (zsh (-(j:ℤ)) x) 0 (Lty y) = Wty y := by rw [wd_zsh,zero_add]; exact q
  rw [← s,wd_cut _ hj,wd_zsh]; congr 1; ring

/-- One type: the mass of the word is the number of its places in the tile, up to the end. -/
lemma one_type (hA : FG.Inv A) (w : List Bool) (n : ℕ) (y : List Bool) :
    |nu.real (A ∩ cy w ∩ {x | kz n x = y})-nu.real (A ∩ Of n y 0)*win w.length (one w) (Wty y)| ≤
      w.length*nu.real (A ∩ Of n y 0) := by
  rw [sum_Of nu_mem,win,Finset.mul_sum]
  change |∑ j ∈ range (Lty y), _-∑ j ∈ range (Lty y), _| ≤ _
  rw [← Finset.sum_sub_distrib]
  set p := nu.real (A ∩ Of n y 0)
  have p0 : 0 ≤ p := measureReal_nonneg
  have ex : ∀ j, j+w.length ≤ Lty y → j < Lty y →
      nu.real (A ∩ cy w ∩ Of n y j) = p*one w (((Wty y).drop j).take w.length) := fun j h1 h2 => by
    unfold one
    split_ifs with q
    · rw [mul_one,show p = _ from (offset_uniform nu_mem hA n h2).symm]
      refine measureReal_congr ?_
      filter_upwards [ae_Xs nu_mem] with x hx
      refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      exact (tile_cut hx h.2 h1).trans q
    · rw [mul_zero,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_Xs nu_mem] with x hx h
      exact q ((tile_cut hx h.2 h1).symm.trans h.1.2)
  refine late_sum w.length (Lty y) p0 (fun j hj => ?_) fun j h hj => ?_
  · have b1 : nu.real (A ∩ cy w ∩ Of n y j) ≤ p := by
      rw [show p = _ from (offset_uniform nu_mem hA n hj).symm]
      exact measureReal_mono fun x h => ⟨h.1.1,h.2⟩
    by_cases h : j+w.length ≤ (Wty y).length
    · rw [ite_eq_left h,ex j h hj,sub_self,abs_zero]; exact p0
    · rw [ite_eq_right h,mul_zero,sub_zero,abs_of_nonneg measureReal_nonneg]; exact b1
  · rw [ite_eq_left (show j+w.length ≤ (Wty y).length from hj),ex j hj h,sub_self]

lemma mass_le (A : Set (ℤ → Bool)) (hy : y ∈ KS n) : nu.real (A ∩ Of n y 0) ≤ 1/(2*3^n) := by
  rw [← nu_Of n y hy]; exact measureReal_mono Set.inter_subset_right

/-- Mass transport for one word. -/
lemma one_mass (hA : FG.Inv A) (w : List Bool) (n : ℕ) :
    |nu.real (A ∩ cy w)-∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win w.length (one w) (Wty y)| ≤
      w.length*(2/3)^n := by
  rw [← sum_kz n (A ∩ cy w),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _y ∈ KS n, (w.length:ℝ)*(1/(2*3^n)) := Finset.sum_le_sum fun y hy =>
        (one_type hA w n y).trans (mul_le_mul_of_nonneg_left (mass_le A hy) (by positivity))
    _ = _ := by
      rw [Finset.sum_const,Es.card_KS',nsmul_eq_mul,div_pow]; push_cast; rw [pow_succ]; field_simp

lemma win_sum (a : ℕ) (f : List Bool → ℝ) (w : List Bool) :
    win a f w = ∑ u ∈ LS a, f u*win a (one u) w := by
  unfold win
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with q
  · have : (w.drop i).take a ∈ LS a := by
      rw [mem_LS,List.length_take,List.length_drop]; omega
    simp only [one,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq (LS a),ite_eq_left this]
  · simp

/-- The mean of a function of `a` letters over an invariant set. -/
noncomputable def V (a : ℕ) (A : Set (ℤ → Bool)) (f : List Bool → ℝ) : ℝ :=
  ∑ u ∈ LS a, nu.real (A ∩ cy u)*f u

/-- **Mass transport.** The mean of `f` over an invariant set is, up to `O((2/3)^n)`, the weighted
sum of its window sums over the tiles of depth `n`. -/
theorem transport (hA : FG.Inv A) (b : Bd a c f) (n : ℕ) :
    |V a A f-∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win a f (Wty y)| ≤ 2^a*(c*a)*(2/3)^n := by
  have e : ∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win a f (Wty y) =
      ∑ u ∈ LS a, (∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win a (one u) (Wty y))*f u := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [win_sum,Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [e,V,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _u ∈ LS a, a*(2/3)^n*c := Finset.sum_le_sum fun u hu => by
        have l := mem_LS.1 hu
        rw [← sub_mul,abs_mul]
        have := one_mass hA u n
        rw [l] at this
        exact mul_le_mul this (b u l) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const,Es.card_LS,nsmul_eq_mul]; push_cast; ring

lemma inv_univ : FG.Inv Set.univ := .mk' MeasurableSet.univ fun _ => by simp

lemma V_int (a : ℕ) (f : List Bool → ℝ) : V a Set.univ f = ∫ x, f (wd x 0 a) ∂nu := by
  have e : (fun x : ℤ → Bool => f (wd x 0 a)) = fun x => ∑ u ∈ LS a, (cy u).indicator (fun _ => f u) x := by
    funext x
    have h : wd x 0 a ∈ LS a := by rw [mem_LS,length_wd]
    rw [Finset.sum_eq_single_of_mem _ h fun u hu hne => ?_]
    · rw [Set.indicator_of_mem]; change wd x 0 (wd x 0 a).length = _; rw [length_wd]
    · refine Set.indicator_of_notMem (fun q => hne ?_) _
      have q : wd x 0 u.length = u := q
      rw [mem_LS.1 hu] at q; exact q.symm
  rw [e,integral_finsetSum _ fun u _ => (integrable_const (f u)).indicator (meas_cy u),V]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_indicator_const _ (meas_cy u),Set.univ_inter,smul_eq_mul]

/-- **Step 3.** The tile averages of centred functions of `a ≥ 1` letters are summable. -/
theorem summable_M (hk : 2 ≤ k) (a0 : 0 < α) (a1 : α ≤ 1) (H : Crit k α) (ha : 1 ≤ a)
    (b : Bd a c f) (h0 : ∫ x, f (wd x 0 a) ∂nu = 0) : Summable fun n => Mn n (win a f) := by
  obtain ⟨C,C0,hC⟩ := odd_sum hk a0 a1 H a
  have c0 := b.nonneg
  set Q := 2*(2^a*(c*a))
  have hY n : |Yf a f n| ≤ Q*2^n := by
    have t := transport inv_univ b n
    rw [V_int,h0,zero_sub,abs_neg] at t
    have e : ∑ y ∈ KS n, nu.real (Set.univ ∩ Of n y 0)*win a f (Wty y) = Yf a f n/(2*3^n) := by
      rw [Yf,Finset.sum_div]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Set.univ_inter,nu_Of n y hy]; ring
    rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*3^n),div_le_iff₀ (by positivity),div_pow] at t
    refine t.trans (le_of_eq ?_)
    simp only [Q]; field_simp
  have K0 : 0 < c+Q+2*a*c+1 := by positivity
  refine summable_of_sum_range_le (fun n => Mn_nonneg n _) (c := (1+C+9*a)*(c+Q+2*a*c+1)*3) fun N => ?_
  refine (iter_sum ha K0 hC N 0 f fun j u hu => ?_).trans ?_
  · rw [zero_add]
    refine (rl_bound ha b hY j u hu).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [zero_add]
    have := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).sum_le_tsum
      (range N) fun _ _ => by positivity
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
    linarith

/-- The centred indicator of a word. -/
noncomputable def cen (w u : List Bool) : ℝ := one w u-nu.real (cy w)

lemma cen_Bd (w : List Bool) (a : ℕ) : Bd a 1 (cen w) := fun u _ => by
  have h1 : nu.real (cy w) ≤ 1 := measureReal_le_one
  have h2 : 0 ≤ nu.real (cy w) := measureReal_nonneg
  unfold cen one; rw [abs_le]; split_ifs <;> constructor <;> linarith

lemma V_cen (A : Set (ℤ → Bool)) (w : List Bool) :
    V w.length A (cen w) = nu.real (A ∩ cy w)-nu.real A*nu.real (cy w) := by
  unfold V cen
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,sum_cy]
  congr 1
  simp only [one,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' (LS w.length),ite_eq_left (mem_LS.2 rfl)]

/-- **Remark (a) after Theorem 2.** If the tile averages of every centred cylinder function come
arbitrarily close to 0, then `ν` is ergodic. -/
theorem ergodic_of_liminf (h : ∀ w : List Bool, w ≠ [] → ∀ ε > 0, ∃ᶠ n in atTop,
    Mn n (win w.length (cen w)) < ε) : Ergodic (zsh 1) nu := by
  have ind : ∀ A, FG.Inv A → ∀ w, nu.real (A ∩ cy w) = nu.real A*nu.real (cy w) := by
    intro A hA w
    by_cases w0 : w = []
    · have : cy w = Set.univ := by subst w0; ext x; simp [cy,wd]
      rw [this,Set.inter_univ]; simp
    have z : ∀ ε > 0, |V w.length A (cen w)| ≤ ε := fun ε e0 => by
      have t : Tendsto (fun n : ℕ => 2^w.length*(1*(w.length:ℝ))*(2/3:ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
          (by norm_num)).const_mul (2^w.length*(1*(w.length:ℝ)))
      obtain ⟨n,h1,h2⟩ := ((h w w0 (ε/2) (by linarith)).and_eventually
        (t.eventually_lt_const (by linarith : (0:ℝ) < ε/2))).exists
      have r := transport hA (cen_Bd w w.length) n
      have s : |∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win w.length (cen w) (Wty y)| ≤
          Mn n (win w.length (cen w)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Mn,Finset.sum_div]
        refine Finset.sum_le_sum fun y hy => ?_
        rw [abs_mul,abs_of_nonneg measureReal_nonneg,div_eq_mul_one_div,mul_comm]
        exact mul_le_mul_of_nonneg_left (mass_le A hy) (abs_nonneg _)
      have q := abs_sub_abs_le_abs_sub (V w.length A (cen w))
        (∑ y ∈ KS n, nu.real (A ∩ Of n y 0)*win w.length (cen w) (Wty y))
      linarith
    have : V w.length A (cen w) = 0 := abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε e => by
      rw [zero_add]; exact z ε e)
    rw [V_cen] at this; linarith
  refine erg_mk nu_mem.2.1 fun A hA hi => ?_
  by_cases h0 : nu A = 0
  · exact .inl h0
  have iA : FG.Inv A := ⟨hA,hi⟩
  have e : cnd nu A = nu := cy_ext (cnd_mem nu_mem iA h0) nu_mem fun w => by
    have r0 : nu.real A ≠ 0 := fun q => h0 ((measureReal_eq_zero_iff).1 q)
    rw [measureReal_def,cnd_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv,Set.inter_comm]
    change (nu.real A)⁻¹*nu.real (A ∩ cy w) = _
    rw [ind A iA w]; field_simp
  right
  rw [← e]; exact cnd_compl hA

lemma cen_int (w : List Bool) : ∫ x, cen w (wd x 0 w.length) ∂nu = 0 := by
  rw [← V_int,V_cen,Set.univ_inter,probReal_univ,one_mul,sub_self]

/-- **Theorem 2 (a finite-table criterion for ergodicity).** -/
theorem theorem2 (hk : 2 ≤ k) (a0 : 0 < α) (a1 : α ≤ 1)
    (H : limsup (fun m : ℕ => T ⌈α*m⌉₊ m (k*m)) atTop < α/k) :
    Summable F ∧ (∀ (a : ℕ) (f : List Bool → ℝ), 1 ≤ a → ∫ x, f (wd x 0 a) ∂nu = 0 →
      Summable fun n => Mn n (win a f)) ∧ Ergodic (zsh 1) nu := by
  refine ⟨summable_F hk a0 a1 H,fun a f ha h0 => ?_,ergodic_of_liminf fun w w0 ε e0 => ?_⟩
  · have b : Bd a (∑ u ∈ LS a, |f u|) f := fun u hu =>
      Finset.single_le_sum (f := fun u => |f u|) (fun _ _ => abs_nonneg _) (mem_LS.2 hu)
    exact summable_M hk a0 a1 H ha b h0
  · have s := summable_M hk a0 a1 H (List.length_pos_iff.2 w0) (cen_Bd w w.length) (cen_int w)
    exact (s.tendsto_atTop_zero.eventually_lt_const e0).frequently

/-- **(2.2′).** -/
theorem theorem2_five (H : limsup (fun m : ℕ => T ⌈(3/4:ℝ)*m⌉₊ m (5*m)) atTop < 3/20) :
    Ergodic (zsh 1) nu :=
  (theorem2 (k := 5) (α := 3/4) (by norm_num) (by norm_num) (by norm_num)
    (H.trans_eq (by norm_num))).2.2

/-- For `h = m` the statistic is the maximum of `R`. -/
lemma T_top (m n : ℕ) : T m m n = mx m (R m n) := by
  have : LS 0 = {[]} := by ext x; rw [mem_LS,Finset.mem_singleton,List.length_eq_zero_iff]
  rw [T,Nat.sub_self,this,Finset.sum_singleton,Lx_nil]; simp

/-- The case `α = 1`, `k = 5`. -/
theorem theorem2_max (H : limsup (fun m : ℕ => mx m (R m (5*m))) atTop < 1/5) :
    Ergodic (zsh 1) nu := by
  refine (theorem2 (k := 5) (α := 1) (by norm_num) one_pos le_rfl ?_).2.2
  simp only [one_mul,Nat.ceil_natCast,T_top]
  exact H.trans_eq (by norm_num)

end Kol.Kc
