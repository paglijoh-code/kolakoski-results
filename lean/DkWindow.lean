import DkDecode
import DkLen

/-! dekking-law, Theorem 6.1(b),(c): typical windows. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open scoped ENNReal
variable {x y : ℤ → Bool}

lemma borel_cantelli {A : ℕ → Set (ℤ → Bool)} {C r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (h : ∀ n, nu.real (A n) ≤ C*r^n) : ∀ᵐ x ∂nu, ∀ᶠ n in atTop, x ∉ A n := by
  refine ae_eventually_notMem ?_
  have s : Summable fun n => nu.real (A n) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) h ((summable_geometric_of_lt_one r0 r1).mul_left C)
  refine ne_of_eq_of_ne (tsum_congr fun n => ?_) s.tsum_ofReal_ne_top
  exact (ofReal_measureReal (measure_ne_top _ _)).symm

lemma tile_le {h k : ℕ} (hk : h ≤ k) (hx : x ∈ Xs) : tl k x ≤ tl h x ∧ th h x ≤ th k x := by
  induction hk with
  | refl => exact ⟨le_rfl,le_rfl⟩
  | @step k _ ih => have := tile_mono k hx; exact ⟨this.1.trans ih.1,ih.2.trans this.2⟩

lemma tendsto_logn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- **γ ≥ log(3/2).** -/
theorem gam_ge : Real.log (3/2) ≤ gam := by
  refine ge_of_tendsto growth_mean ((eventually_gt_atTop 0).mono fun h h0 => ?_)
  have hp : (0:ℝ) < h := by exact_mod_cast h0
  rw [le_div_iff₀ hp]
  have B : (0:ℝ) < (3/2)^h := by positivity
  have i1 : Integrable (fun x => Real.log (ln h x)) nu := by
    refine .of_bound (measurable_ln h).log.aestronglyMeasurable (h*Real.log 2) ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have b := log_ln_bounds h hx
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2
  have i2 : Integrable (fun x => (ln h x)⁻¹) nu := by
    refine .of_bound (measurable_ln h).inv.aestronglyMeasurable 1 ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have b := one_le_ln h hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ b
  have k : ∫ x, ((h:ℝ)*Real.log (3/2)+1-(3/2)^h*(ln h x)⁻¹) ∂nu ≤ ∫ x, Real.log (ln h x) ∂nu := by
    refine integral_mono_ae ((integrable_const _).sub (i2.const_mul _)) i1 ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have b := one_le_ln h hx
    have p : 0 < ln h x := by linarith
    have q := Real.log_le_sub_one_of_pos (mul_pos B (inv_pos.2 p))
    rw [Real.log_mul B.ne' (inv_pos.2 p).ne',Real.log_inv,Real.log_pow] at q
    change _ ≤ Real.log (ln h x)
    linarith
  rw [integral_sub (integrable_const _) (i2.const_mul _),integral_const_mul,mean_inv,← mul_pow,
    integral_const,probReal_univ] at k
  norm_num at k
  linarith

lemma gam_pos : 0 < gam := (Real.log_pos (by norm_num)).trans_le gam_ge

/-! ### (b), left inclusion -/
lemma cover_long (h n : ℕ) {M : ℝ} (hM : 0 < M) :
    nu.real {x | M ≤ ln h x ∧ ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} ≤ 2*n/M := by
  rw [← sum_kz h]
  refine (Finset.sum_le_sum (g := fun w => 2*n/M*HH h w) fun w hw => ?_).trans (le_of_eq ?_)
  · by_cases g : M ≤ Lty w
    · refine (measureReal_mono (inter_subset_inter_left _ (show {x | M ≤ ln h x ∧ ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} ⊆
        {x | ¬(tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x)} from fun _ k => k.2))
        (measure_ne_top _ _)).trans ((cover_key h n hw).trans ?_)
      have : (1:ℝ) ≤ Lty w/M := (one_le_div hM).2 g
      calc _ ≤ 2*n*(1/(2*3^h))*(Lty w/M) := le_mul_of_one_le_right (by positivity) this
        _ = _ := by unfold HH; ring
    · refine le_trans (le_of_eq ?_) (show 0 ≤ 2*n/M*HH h w by unfold HH; positivity)
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (show _ ⊆ Xsᶜ from ?_) (ae_iff.1 (ae_Xs nu_mem))
      rintro x ⟨a,b⟩ hx
      have b : kz h x = w := b
      have a := a.1
      rw [ln_eq h hx,b] at a
      exact g a
  · rw [← Finset.mul_sum,sum_HH,mul_one]

theorem big_cover {c : ℝ} (hc : 1 < c*gam) : ∀ᵐ x ∂nu, ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
    c*Real.log n ≤ h → tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x := by
  have g0 := gam_pos
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c',h1,h2⟩ := exists_between ((div_lt_iff₀ g0).2 hc)
  have c0 : 0 < c' := (div_pos one_pos g0).trans h1
  rw [div_lt_iff₀ g0] at h1
  obtain ⟨g,h3,h4⟩ := exists_between ((div_lt_iff₀ c0).2 (by linarith : 1 < gam*c'))
  have gp : 0 < g := (div_pos one_pos c0).trans h3
  rw [div_lt_iff₀ c0] at h3
  let H (k : ℕ) : ℕ := ⌈c'*(k*Real.log 2)⌉₊
  set R := Real.exp (g*c'*Real.log 2) with hR
  have R2 : 2 < R := by
    rw [hR,← Real.log_lt_iff_lt_exp (by norm_num)]; exact (lt_mul_iff_one_lt_left l2).2 h3
  have R0 : 0 < R := by linarith
  have HT : Tendsto H atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_natCast_atTop_atTop.atTop_mul_const l2).const_mul_atTop c0)
  have bc := borel_cantelli (C := 2) (r := 2/R) (A := fun k : ℕ => {x | R^k ≤ ln (H k) x ∧
    ¬(tl (H k) x ≤ -((2^k:ℕ):ℤ) ∧ ((2^k:ℕ):ℤ) < th (H k) x)}) (by positivity) ((div_lt_one R0).2 R2)
    fun k => (cover_long _ _ (by positivity)).trans (le_of_eq (by push_cast; rw [div_pow]; ring))
  filter_upwards [bc,growth,ae_Xs nu_mem] with x b G hx
  have G' := HT.eventually ((G.eventually (lt_mem_nhds h4)).and (eventually_gt_atTop 0))
  have T : Tendsto (fun n : ℕ => Nat.log 2 n+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => (eventually_ge_atTop (2^k)).mono fun n hn => ?_
    have := Nat.le_log_of_pow_le (by norm_num) hn
    omega
  have E : ∀ᶠ n : ℕ in atTop, c'*(2*Real.log 2)+1 ≤ (c-c')*Real.log n :=
    (tendsto_logn.const_mul_atTop (sub_pos.2 h2)).eventually_ge_atTop _
  filter_upwards [T.eventually (b.and G'),E,eventually_gt_atTop 0] with n ⟨p,q1,q2⟩ e n0 h hh
  set k := Nat.log 2 n+1 with hk
  have kn : n < 2^k := Nat.lt_pow_succ_log_self (by norm_num) n
  have nk : 2^(k-1) ≤ n := Nat.pow_log_le_self 2 n0.ne'
  have Hp : (0:ℝ) < H k := by exact_mod_cast q2
  have Hl : c'*(k*Real.log 2) ≤ H k := Nat.le_ceil _
  have long : R^k ≤ ln (H k) x := by
    have p := ln_pos (H k) hx
    rw [lt_div_iff₀ Hp] at q1
    rw [← Real.log_le_log_iff (by positivity) p,Real.log_pow,hR,Real.log_exp]
    nlinarith
  have cov : tl (H k) x ≤ -((2^k:ℕ):ℤ) ∧ ((2^k:ℕ):ℤ) < th (H k) x := by
    by_contra g; exact p ⟨long,g⟩
  have le : H k ≤ h := by
    have u : (H k:ℝ) < c'*(k*Real.log 2)+1 := Nat.ceil_lt_add_one (by positivity)
    have v : ((k-1:ℕ):ℝ)*Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast nk)
    have w : ((k-1:ℕ):ℝ) = k-1 := by rw [hk]; push_cast; ring
    rw [w] at v
    have : (H k:ℝ) ≤ h := by nlinarith
    exact_mod_cast this
  have mo := tile_le le hx
  have : (n:ℤ) < ((2^k:ℕ):ℤ) := by exact_mod_cast kn
  omega

/-! ### (b), right inclusion -/
theorem tiles_small {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ x ∂nu, ∀ᶠ h : ℕ in atTop, ∀ i : ℤ, -8 ≤ i → i ≤ 8 →
    (gp h i x : ℝ) ≤ Real.exp ((gam+δ)*h) := by
  have bc := borel_cantelli (C := 17) (r := Real.exp (-(δ/2))) (A := fun h : ℕ => ⋃ i ∈ Finset.Icc (-8:ℤ) 8,
    {x | ln h x ≤ Real.exp ((gam+δ/2)*h) ∧ Real.exp ((gam+δ)*h) < gp h i x}) (Real.exp_pos _).le
    (by rw [Real.exp_lt_one_iff]; linarith) fun h => by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        neighbour nu_mem h i (Real.exp_pos _).le (Real.exp_pos _)).trans (le_of_eq ?_))
      rw [Int.card_Icc,nsmul_eq_mul,← Real.exp_sub,← Real.exp_nat_mul]
      norm_num
      ring
  filter_upwards [bc,growth,ae_Xs nu_mem] with x b G hx
  filter_upwards [b,G.eventually (gt_mem_nhds (show gam < gam+δ/2 by linarith)),eventually_gt_atTop 0]
    with h p q h0 i i1 i2
  by_contra! g
  refine p (mem_biUnion (Finset.mem_Icc.2 ⟨i1,i2⟩) ⟨?_,g⟩)
  have hp : (0:ℝ) < h := by exact_mod_cast h0
  rw [div_lt_iff₀ hp] at q
  exact ((Real.log_lt_iff_lt_exp (ln_pos h hx)).1 q).le

/-- The eight tiles on either side stay within 8G or 9G of the origin. -/
lemma ends_small (h : ℕ) (hx : x ∈ Xs) {G : ℝ} (g : ∀ i : ℤ, -8 ≤ i → i ≤ 8 → (gp h i x : ℝ) ≤ G) :
    ∀ n : ℕ, n ≤ 8 → (En h x n : ℝ) ≤ n*G ∧ -((n+1)*G) < En h x (-(n:ℤ)) := by
  have p := tl_nonpos_th_pos h hx
  rw [← En_zero,← En_one] at p
  intro n
  induction n with
  | zero =>
    intro _
    have a := g 0 (by norm_num) (by norm_num)
    have e : (En h x 1 : ℝ) = En h x 0+gp h 0 x := by unfold gp; push_cast; ring_nf
    have p1 : (En h x 0 : ℝ) ≤ 0 := by exact_mod_cast p.1
    have p2 : (0:ℝ) < En h x 1 := by exact_mod_cast p.2
    constructor
    · simpa using p1
    · norm_num; linarith
  | succ n ih =>
    intro hn
    obtain ⟨a,b⟩ := ih (by omega)
    have u := g n (by omega) (by omega)
    have v := g (-(n:ℤ)-1) (by omega) (by omega)
    have e1 : (En h x ((n+1:ℕ):ℤ) : ℝ) = En h x n+gp h n x := by unfold gp; push_cast; ring
    have e2 : (En h x (-((n+1:ℕ):ℤ)) : ℝ) = En h x (-(n:ℤ))-gp h (-(n:ℤ)-1) x := by
      unfold gp; rw [sub_add_cancel]; push_cast; ring_nf
    rw [e1,e2]; push_cast
    constructor <;> linarith

/-- The points that agree with x on [a,b]. -/
def Win (x : ℤ → Bool) (a b : ℤ) : Set (ℤ → Bool) := {y | ∀ z, a ≤ z → z ≤ b → x z = y z}

lemma Win_mass (x : ℤ → Bool) (a : ℤ) (n : ℕ) : nu.real (Win x a (a+n)) = m (wd x a (n+1)) := by
  rw [← m_at _ a]
  congr 1
  ext y
  have l : (wd x a (n+1)).length = n+1 := by simp [wd]
  change _ ↔ wd y a (wd x a (n+1)).length = _
  rw [l]
  constructor
  · intro h
    exact Kol.FC.wd_congr _ fun i hi => (h _ (by omega) (by omega)).symm
  · intro h z z1 z2
    have := congrFun (List.ofFn_injective h) ⟨(z-a).toNat,by omega⟩
    have e : a+((z-a).toNat:ℤ) = z := by omega
    change y (a+((z-a).toNat:ℤ)) = x (a+((z-a).toNat:ℤ)) at this
    rw [e] at this; exact this.symm

lemma window_mass (h : ℕ) (hx : x ∈ Xs) {a b i : ℤ} (ha : a < En h x (i-3)) (hb : En h x (i+4) ≤ b) :
    nu.real (Win x a b) ≤ 1/(2*3^h) := by
  set s := En h x i
  have E := En_zsh h hx (z := s) (i := i) ⟨le_rfl,En_mono h hx (lt_add_one i)⟩
  rw [← cell_mass h (zsh s x 0) (addr h (zsh s x)),
    ← (mp_zsh nu_mem s).measureReal_preimage (meas_cell _ _ _).nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs nu_mem] with y hy w
  have k := decode' h (zsh_mem_Xs hx s) (zsh_mem_Xs hy s) (p := a-s) (q := b-s)
    (fun z z1 z2 => w _ (by omega) (by omega)) (by rw [E]; exact sub_lt_sub_right ha s)
    (by rw [E]; exact sub_le_sub_right hb s)
  exact ⟨k.1.symm,k.2.symm⟩

theorem small_windows {c : ℝ} (c0 : 0 < c) (hc : c*gam < 1) : ∀ᵐ x ∂nu, ∀ᶠ n : ℕ in atTop,
    (∀ y ∈ Xs, y ∈ Win x (-(n:ℤ)) n → x 0 = y 0 ∧ addr ⌊c*Real.log n⌋₊ x = addr ⌊c*Real.log n⌋₊ y) ∧
    nu.real (Win x 0 n) ≤ 1/(2*3^⌊c*Real.log n⌋₊) ∧
    nu.real (Win x (-(n:ℤ)) 0) ≤ 1/(2*3^⌊c*Real.log n⌋₊) := by
  obtain ⟨g,h1,h2⟩ := exists_between ((lt_div_iff₀ c0).2 (by linarith : gam*c < 1))
  rw [lt_div_iff₀ c0] at h2
  have T : Tendsto (fun n : ℕ => ⌊c*Real.log n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_logn.const_mul_atTop c0)
  have E : ∀ᶠ n : ℕ in atTop, Real.log 8 ≤ (1-g*c)*Real.log n :=
    (tendsto_logn.const_mul_atTop (by linarith)).eventually_ge_atTop _
  filter_upwards [tiles_small (sub_pos.2 h1),ae_Xs nu_mem] with x t hx
  filter_upwards [T.eventually t,E,eventually_ge_atTop 1] with n a e n1
  set h := ⌊c*Real.log n⌋₊
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n1)
  have B : 8*Real.exp ((gam+(g-gam))*h) ≤ n := by
    have f : (h:ℝ) ≤ c*Real.log n := Nat.floor_le (by positivity)
    have : (8:ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
    rw [this,← Real.exp_add,← Real.le_log_iff_exp_le np]
    have := mul_le_mul_of_nonneg_left f (gam_pos.trans h1).le
    linarith
  have q := ends_small h hx a
  have G0 := Real.exp_pos ((gam+(g-gam))*h)
  have up (k : ℕ) (hk : k ≤ 8) : En h x k ≤ n := by
    have u := (q k hk).1
    have : (k:ℝ) ≤ 8 := by exact_mod_cast hk
    have : (En h x k : ℝ) ≤ n := u.trans ((mul_le_mul_of_nonneg_right this G0.le).trans B)
    exact_mod_cast this
  have dn (k : ℕ) (hk : k ≤ 7) : -(n:ℤ) < En h x (-(k:ℤ)) := by
    have u := (q k (by omega)).2
    have : (k:ℝ)+1 ≤ 8 := by exact_mod_cast (by omega : k+1 ≤ 8)
    have : -(n:ℝ) < En h x (-(k:ℤ)) :=
      (neg_le_neg ((mul_le_mul_of_nonneg_right this G0.le).trans B)).trans_lt u
    exact_mod_cast this
  have p := tl_nonpos_th_pos h hx
  rw [← En_zero,← En_one] at p
  have d7 : -(n:ℤ) < En h x (-4-3) := by have := dn 7 le_rfl; norm_num at this ⊢; exact this
  refine ⟨fun y hy w => decode' h hx hy w (dn 3 (by norm_num)) (up 4 (by norm_num)),
    window_mass h hx (i := 4) p.2 (up 8 le_rfl),window_mass h hx (i := -4) d7 p.1⟩

/-- Points with the same letter and h-address as x. -/
def Ad (h : ℕ) (x : ℤ → Bool) : Set (ℤ → Bool) := {y | y ∈ Xs ∧ y 0 = x 0 ∧ addr h y = addr h x}

lemma addr_apply (h : ℕ) (x : ℤ → Bool) (i : Fin h) : addr h x i = dig (DD^[i] x) := rfl
lemma Ad_anti {h k : ℕ} (hk : h ≤ k) : Ad k x ⊆ Ad h x := fun _ ⟨a,b,c⟩ => ⟨a,b,funext fun i =>
  congrFun c ⟨i,i.2.trans_le hk⟩⟩

lemma Ad_Win {h n : ℕ} (hx : x ∈ Xs) (c : tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x) :
    Ad h x ⊆ Win x (-(n:ℤ)) n := by
  rintro y ⟨hy,h0,ha⟩ z z1 z2
  obtain ⟨k,l⟩ := key_of_addr h hy hx h0 ha
  have a := wd_tile h hx
  have b := wd_tile h hy
  have e : th h y-tl h y = th h x-tl h x := by rw [ln_int h hy,ln_int h hx,k]
  rw [e,k,← a,l] at b
  have := congrFun (List.ofFn_injective b) ⟨(z-tl h x).toNat,by omega⟩
  have e : tl h x+((z-tl h x).toNat:ℤ) = z := by omega
  change y (tl h x+((z-tl h x).toNat:ℤ)) = x (tl h x+((z-tl h x).toNat:ℤ)) at this
  rw [e] at this; exact this.symm

lemma Ad_mass (h : ℕ) (x : ℤ → Bool) : nu.real (Ad h x) = 1/(2*3^h) := by
  rw [← cell_mass h (x 0) (addr h x)]
  exact measureReal_congr (by
    filter_upwards [ae_Xs nu_mem] with y hy
    exact ⟨fun a => a.2,fun a => ⟨hy,a⟩⟩)

/-- **Theorem 6.1(b).** -/
theorem theorem_61b : ∀ᵐ x ∂nu, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n : ℕ in atTop,
    Ad ⌈(1+ε)*Real.log n/gam⌉₊ x ⊆ Win x (-(n:ℤ)) n ∩ Xs ∧
    Win x (-(n:ℤ)) n ∩ Xs ⊆ Ad ⌊(1-ε)*Real.log n/gam⌋₊ x := by
  have g0 := gam_pos
  have A : ∀ᵐ x ∂nu, ∀ c : ℚ, 1 < c*gam → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      c*Real.log n ≤ h → tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => big_cover h
  have B : ∀ᵐ x ∂nu, ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᶠ n : ℕ in atTop, ∀ y ∈ Xs,
      y ∈ Win x (-(n:ℤ)) n → x 0 = y 0 ∧ addr ⌊c*Real.log n⌋₊ x = addr ⌊c*Real.log n⌋₊ y :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
      (small_windows h h').mono fun x a => a.mono fun n b => b.1
  filter_upwards [A,B,ae_Xs nu_mem] with x a b hx ε e0 e1
  obtain ⟨c,c1,c2⟩ := exists_rat_btwn (div_lt_div_of_pos_right (by linarith : 1 < 1+ε) g0)
  obtain ⟨d,d1,d2⟩ := exists_rat_btwn (div_lt_div_of_pos_right (by linarith : 1-ε < 1) g0)
  have d0 : (0:ℝ) < d := (div_pos (by linarith) g0).trans d1
  filter_upwards [a c ((div_lt_iff₀ g0).1 c1),b d d0 ((lt_div_iff₀ g0).1 d2),eventually_ge_atTop 1]
    with n p q n1
  have l0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast n1)
  constructor
  · intro y hy
    refine ⟨Ad_Win hx (p _ (le_trans ?_ (Nat.le_ceil _))) hy,hy.1⟩
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right c2.le l0
  · rintro y ⟨w,hy⟩
    have k := q y hy w
    refine Ad_anti (Nat.floor_le_floor ?_) ⟨hy,k.1.symm,k.2.symm⟩
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right d1.le l0

/-! ### (c) -/
lemma squeeze {f : ℕ → ℝ} {a K : ℝ} (ha : 0 < a)
    (lo : ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ e > (0:ℝ), ∀ᶠ n : ℕ in atTop, (a-e)*(c*Real.log n)-K ≤ f n)
    (hi : ∀ c : ℚ, 1 < c*gam → ∀ e > (0:ℝ), ∀ᶠ n : ℕ in atTop, f n ≤ (a+e)*(c*Real.log n)+K) :
    Tendsto (fun n : ℕ => f n/Real.log n) atTop (𝓝 (a/gam)) := by
  have g0 := gam_pos
  have big (s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, K < s*Real.log n :=
    (tendsto_logn.const_mul_atTop hs).eventually_gt_atTop _
  refine tendsto_order.2 ⟨fun r hr => ?_,fun r hr => ?_⟩
  · have h : max 0 (r/a) < 1/gam := max_lt (by positivity) (by
      rw [div_lt_div_iff₀ ha g0]; rw [lt_div_iff₀ g0] at hr; linarith)
    obtain ⟨c,c1,c2⟩ := exists_rat_btwn h
    obtain ⟨c0,c1⟩ := max_lt_iff.1 c1
    rw [div_lt_iff₀ ha] at c1
    have e0 : 0 < (c*a-r)/(2*c) := div_pos (by linarith) (by linarith)
    filter_upwards [lo c c0 ((lt_div_iff₀ g0).1 c2) _ e0,big ((c*a-r)/2) (by linarith),
      tendsto_logn.eventually_gt_atTop 0] with n p q l
    rw [lt_div_iff₀ l]
    have : (a-(c*a-r)/(2*c))*(c*Real.log n) = (c*a-(c*a-r)/2)*Real.log n := by field_simp
    rw [this] at p
    linarith
  · have h : 1/gam < r/a := by
      have hr : a/gam < r := hr
      rw [div_lt_div_iff₀ g0 ha]; rw [div_lt_iff₀ g0] at hr; linarith
    obtain ⟨c,c1,c2⟩ := exists_rat_btwn h
    have c0 : (0:ℝ) < c := (div_pos one_pos g0).trans c1
    rw [lt_div_iff₀ ha] at c2
    have e0 : 0 < (r-c*a)/(2*c) := div_pos (by linarith) (by linarith)
    filter_upwards [hi c ((div_lt_iff₀ g0).1 c1) _ e0,big ((r-c*a)/2) (by linarith),
      tendsto_logn.eventually_gt_atTop 0] with n p q l
    rw [div_lt_iff₀ l]
    have : (a+(r-c*a)/(2*c))*(c*Real.log n) = (c*a+(r-c*a)/2)*Real.log n := by field_simp
    rw [this] at p
    linarith

lemma log_mM (h : ℕ) : -Real.log (1/(2*3^h)) = Real.log 2+h*Real.log 3 := by
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) (by positivity),Real.log_pow]; ring

lemma Win_anti {a b a' b' : ℤ} (h : a ≤ a') (k : b' ≤ b) : Win x a b ⊆ Win x a' b' :=
  fun _ w z z1 z2 => w z (h.trans z1) (z2.trans k)

/-- **Theorem 6.1(c)**: the window [-n,n] and the two one-sided windows. -/
theorem theorem_61c : ∀ᵐ x ∂nu,
    Tendsto (fun n : ℕ => -Real.log (nu.real (Win x (-(n:ℤ)) n))/Real.log n) atTop
      (𝓝 (Real.log 3/gam)) ∧
    Tendsto (fun n : ℕ => -Real.log (nu.real (Win x 0 n))/Real.log n) atTop (𝓝 (Real.log 3/gam)) ∧
    Tendsto (fun n : ℕ => -Real.log (nu.real (Win x (-(n:ℤ)) 0))/Real.log n) atTop
      (𝓝 (Real.log 3/gam)) := by
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have A : ∀ᵐ x ∂nu, ∀ c : ℚ, 1 < c*gam → ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      c*Real.log n ≤ h → tl h x ≤ -(n:ℤ) ∧ (n:ℤ) < th h x :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => big_cover h
  have B : ∀ᵐ x ∂nu, ∀ c : ℚ, (0:ℝ) < c → c*gam < 1 → ∀ᶠ n : ℕ in atTop,
      nu.real (Win x 0 n) ≤ 1/(2*3^⌊c*Real.log n⌋₊) ∧
      nu.real (Win x (-(n:ℤ)) 0) ≤ 1/(2*3^⌊c*Real.log n⌋₊) :=
    ae_all_iff.2 fun c => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
      (small_windows h h').mono fun x a => a.mono fun n b => b.2
  filter_upwards [A,B,ae_Xs nu_mem] with x a b hx
  have key (F : ℕ → Set (ℤ → Bool)) (h1 : ∀ n : ℕ, Win x (-(n:ℤ)) n ⊆ F n)
      (h2 : ∀ n : ℕ, F n ⊆ Win x 0 n ∨ F n ⊆ Win x (-(n:ℤ)) 0) :
      Tendsto (fun n : ℕ => -Real.log (nu.real (F n))/Real.log n) atTop (𝓝 (Real.log 3/gam)) := by
    have up (c : ℚ) (hc : 1 < c*gam) : ∀ᶠ n : ℕ in atTop,
        1/(2*3^⌈c*Real.log n⌉₊) ≤ nu.real (F n) := (a c hc).mono fun n p => by
      rw [← Ad_mass _ x]
      exact measureReal_mono ((Ad_Win hx (p _ (Nat.le_ceil _))).trans (h1 n)) (measure_ne_top _ _)
    have pos : ∀ᶠ n : ℕ in atTop, 0 < nu.real (F n) := by
      obtain ⟨c,c1,-⟩ := exists_rat_btwn (lt_add_one (1/gam))
      exact (up c ((div_lt_iff₀ gam_pos).1 c1)).mono fun n p => lt_of_lt_of_le (by positivity) p
    refine squeeze (K := Real.log 2+Real.log 3) l3 (fun c c0 hc e e0 => ?_) fun c hc e e0 => ?_
    · filter_upwards [b c c0 hc,pos,tendsto_logn.eventually_gt_atTop 0] with n p q l
      have u : nu.real (F n) ≤ 1/(2*3^⌊c*Real.log n⌋₊) := by
        rcases h2 n with k | k
        · exact (measureReal_mono k (measure_ne_top _ _)).trans p.1
        · exact (measureReal_mono k (measure_ne_top _ _)).trans p.2
      have v := neg_le_neg (Real.log_le_log q u)
      rw [log_mM] at v
      have w := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (c*Real.log n)).le l3.le
      have : 0 < e*(c*Real.log n) := by positivity
      linarith
    · have c0 : (0:ℝ) < c := pos_of_mul_pos_left (one_pos.trans hc) gam_pos.le
      filter_upwards [up c hc,tendsto_logn.eventually_gt_atTop 0] with n p l
      have v := neg_le_neg (Real.log_le_log (by positivity) p)
      rw [log_mM] at v
      have w := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ c*Real.log n)).le l3.le
      have : 0 < e*(c*Real.log n) := by positivity
      linarith
  exact ⟨key _ (fun _ => Subset.rfl) fun n => .inl (Win_anti (by omega) le_rfl),
    key _ (fun n => Win_anti (by omega) le_rfl) fun _ => .inl Subset.rfl,
    key _ (fun n => Win_anti le_rfl (by omega)) fun _ => .inr Subset.rfl⟩

end Kol.Dk
#print axioms Kol.Dk.theorem_61b
#print axioms Kol.Dk.theorem_61c
#print axioms Kol.Dk.gam_ge
