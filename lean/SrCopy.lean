import SrGrow

/-! short-returns, Remark 4 after Corollary U: the number of copies of the type of site 0 in its tile. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

open Classical in
/-- N(n,H): the number of n-cells of the type of the n-cell of site 0 in the H-cell of site 0. -/
noncomputable def NN (n H : ℕ) (x : ℤ → Bool) : ℕ :=
  ((Finset.Ico (tl H x) (th H x)).filter fun z => tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x).card

/-- The share of the type is N·L_n/L_H. -/
lemma share_eq {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) :
    pt n H (kz n x) x = NN n H x*ln n x/ln H x := by
  classical
  set v := kz n x with hv
  have up {z : ℤ} (hz : tl H x ≤ z ∧ z < th H x) (k : kz n (zsh z x) = v) :
      let s := z+tl n (zsh z x)
      (tl H x ≤ s ∧ s < th H x) ∧ tl n (zsh s x) = 0 ∧ kz n (zsh s x) = v ∧ s ≤ z ∧ z < s+Lty v := by
    have hy := zsh_mem_Xs hx z
    have t := tl_nonpos_th_pos n hy
    have a := tile_le h hy
    have b := tile_zsh H hx hz
    have c := tile_zsh n hy (z := tl n (zsh z x)) ⟨le_rfl,by omega⟩
    have d := kz_zsh n hy (z := tl n (zsh z x)) ⟨le_rfl,by omega⟩
    rw [zsh_zsh] at c d
    have l := ln_int n hy
    rw [k] at l d
    rw [add_comm] at c d
    exact ⟨by omega,by omega,d,by omega,by omega⟩
  have down {s z : ℤ} (hs : tl H x ≤ s ∧ s < th H x) (s0 : tl n (zsh s x) = 0) (k : kz n (zsh s x) = v)
      (hz : s ≤ z ∧ z < s+Lty v) :
      (tl H x ≤ z ∧ z < th H x) ∧ kz n (zsh z x) = v ∧ z+tl n (zsh z x) = s := by
    have hy := zsh_mem_Xs hx s
    have a := tile_le h hy
    have b := tile_zsh H hx hs
    have l := ln_int n hy
    rw [k,s0] at l
    have c := tile_zsh n hy (z := z-s) (by omega)
    have d := kz_zsh n hy (z := z-s) (by omega)
    rw [zsh_zsh,sub_add_cancel] at c d
    exact ⟨by omega,d.trans k,by omega⟩
  have e : ∑ z ∈ Finset.Ico (tl H x) (th H x), {y | kz n y = v}.indicator (fun _ => (1:ℝ)) (zsh z x) =
      (((Finset.Ico (tl H x) (th H x)).filter fun z => kz n (zsh z x) = v).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun z _ => by simp only [indicator,Set.mem_ofPred_eq]
  have f : ((Finset.Ico (tl H x) (th H x)).filter fun z => kz n (zsh z x) = v).card = NN n H x*Lty v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z => z+tl n (zsh z x)) (t :=
      (Finset.Ico (tl H x) (th H x)).filter fun z => tl n (zsh z x) = 0 ∧ kz n (zsh z x) = kz n x)]
    · rw [NN,← smul_eq_mul]
      refine Finset.sum_const_nat fun s hs => ?_
      simp only [Finset.mem_filter,Finset.mem_Ico] at hs
      have : (((Finset.Ico (tl H x) (th H x)).filter fun z => kz n (zsh z x) = v).filter
          fun z => z+tl n (zsh z x) = s) = Finset.Ico s (s+Lty v) := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_Ico]
        constructor
        · rintro ⟨⟨a,b⟩,c⟩
          have := up a b
          rw [c] at this; exact this.2.2.2
        · intro a
          obtain ⟨p,q,r⟩ := down hs.1 hs.2.1 hs.2.2 a
          exact ⟨⟨p,q⟩,r⟩
      rw [this,Int.card_Ico]; omega
    · intro z hz
      simp only [Finset.coe_filter,Finset.mem_Ico,Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨a,b,c,-⟩ := up hz.1 hz.2
      exact ⟨a,b,c⟩
  unfold pt tileAvg
  rw [e,f,ln_eq n hx]; push_cast; rfl

lemma NN_pos {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : 1 ≤ NN n H x := by
  classical
  have t := tl_nonpos_th_pos n hx
  have a := tile_le h hx
  have b := tl_nonpos_th_pos H hx
  refine Finset.card_pos.2 ⟨tl n x,?_⟩
  simp only [Finset.mem_filter,Finset.mem_Ico]
  exact ⟨by omega,by rw [(tile_zsh n hx ⟨le_rfl,by omega⟩).1,sub_self],kz_zsh n hx ⟨le_rfl,by omega⟩⟩

/-- −log of the share of the type is log(L_H/L_n) − log N. -/
lemma share_log {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) : -Real.log (pt n H (kz n x) x) =
    Real.log (ln H x/ln n x)-Real.log (NN n H x) := by
  have a := (ln_pos n hx).ne'
  have b := (ln_pos H hx).ne'
  have c : (NN n H x:ℝ) ≠ 0 := by have := NN_pos h hx; positivity
  rw [share_eq h hx,Real.log_div (mul_ne_zero c a) b,Real.log_mul c a,Real.log_div b a]; ring

lemma pt_le_one (n H : ℕ) (v : List Bool) (hx : x ∈ Xs) : pt n H v x ≤ 1 := by
  by_cases k : v ∈ KS n
  · exact pt_sum n H hx ▸ Finset.single_le_sum (f := fun v => pt n H v x)
      (fun v _ => pt_nonneg n H v hx) k
  · refine (le_of_eq (pt_zero n H v hx |>.2 fun z _ _ e => k (e ▸ kz_mem_KS n _))).trans zero_le_one

lemma logN_bounds {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) :
    0 ≤ Real.log (NN n H x) ∧ Real.log (NN n H x) ≤ Real.log (ln H x/ln n x) := by
  refine ⟨Real.log_natCast_nonneg _,?_⟩
  have := share_log h hx
  have p := Real.log_nonpos (pt_nonneg n H (kz n x) hx) (pt_le_one n H _ hx)
  linarith

lemma share_meas (n H : ℕ) : Measurable fun x => -Real.log (pt n H (kz n x) x) :=
  (meas_key n fun v => measurable_pt n H v).log.neg
lemma lr_int {n H : ℕ} (h : n ≤ H) : Integrable (fun x => Real.log (ln H x/ln n x)) nu :=
  .of_bound ((measurable_ln H).div (measurable_ln n)).log.aestronglyMeasurable (H*Real.log 2)
    ((ae_Xs nu_mem).mono fun x hx => by
      obtain ⟨a,b⟩ := log_div_bounds h hx
      rwa [Real.norm_eq_abs,abs_of_nonneg a])
lemma logN_int {n H : ℕ} (h : n ≤ H) : Integrable (fun x => Real.log (NN n H x)) nu := by
  refine (lr_int h).mono' ((((measurable_ln H).div (measurable_ln n)).log.sub
    (share_meas n H)).aestronglyMeasurable.congr ((ae_Xs nu_mem).mono fun x hx => ?_))
    ((ae_Xs nu_mem).mono fun x hx => ?_)
  · have := share_log h hx
    simp only [Pi.sub_apply,Pi.div_apply]; rw [this]; ring
  · obtain ⟨a,b⟩ := logN_bounds h hx
    rwa [Real.norm_eq_abs,abs_of_nonneg a]

/-- **Remark 4**: 𝔼 Ent_n(t) = 𝔼 log(L_H/L_n) − 𝔼 log N. -/
theorem copies_eq {n H : ℕ} (h : n ≤ H) :
    ENT n H = ∫ x, Real.log (ln H x/ln n x) ∂nu-∫ x, Real.log (NN n H x) ∂nu := by
  rw [ENT,Ent_eq nu_mem h,Hc_cell nu_mem h (fm_kz H) (kz_const H) fun _ _ _ _ k => k,
    ← integral_sub (lr_int h) (logN_int h)]
  exact integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => share_log h hx)

lemma ceil_bound {θ : ℝ} (h0 : 0 ≤ θ) (n : ℕ) : ((n+⌈θ*n⌉₊:ℕ):ℝ) ≤ (θ+2)*n := by
  rcases Nat.eq_zero_or_pos n with z | z
  · simp [z]
  have z : (1:ℝ) ≤ n := Nat.one_le_cast.2 z
  have := Nat.ceil_lt_add_one (show 0 ≤ θ*n by positivity)
  push_cast; linarith

/-- **Remark 4**: 𝔟 ≥ αθ − liminf (1/n)𝔼 log N(n,⌈θn⌉). -/
theorem copies_bound {θ c : ℝ} (h0 : 0 ≤ θ)
    (h : ∃ᶠ n : ℕ in atTop, ∫ x, Real.log (NN n (n+⌈θ*n⌉₊) x) ∂nu ≤ c*n) :
    gam*θ-c ≤ bal*Real.log 2 := by
  have r := random_height (k := fun n _ => n+⌈θ*n⌉₊) (fun n => measurable_const) (C := θ+2)
    fun n x _ => ⟨Nat.le_add_right _ _,ceil_bound h0 n⟩
  have t := proposition_six.2.2.2.2.2.sub r
  rw [sub_zero] at t
  refine ge_of_tendsto_of_frequently t ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨k,p⟩
  have p : (0:ℝ) < n := Nat.cast_pos.2 p
  have a := theorem_one_a (Nat.le_add_right n ⌈θ*n⌉₊)
  rw [copies_eq (Nat.le_add_right _ _)] at a
  have b := mul_le_mul_of_nonneg_left (Nat.le_ceil (θ*n)) gam_pos.le
  have e : ∫ _x : ℤ → Bool, (((n+⌈θ*n⌉₊:ℕ):ℝ)-n) ∂nu = ⌈θ*n⌉₊ := by
    rw [integral_const,probReal_univ,one_smul]; push_cast; ring
  rw [e,← sub_div,le_div_iff₀ p]
  linarith

/-- **Remark 4**: few copies in the cells of twice the height give a balanced ergodic law. -/
theorem copies_exists {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ n : ℕ in atTop, ∫ x, Real.log (NN n (n+n) x) ∂nu ≤ (gam-c)*n) :
    0 < bal ∧ ∃ η, Gd η ∧ η.map Kol.OM.cpl = η := by
  have := copies_bound (θ := 1) (c := gam-c) zero_le_one (h.mono fun n k => by rwa [one_mul,Nat.ceil_natCast])
  have p : 0 < bal := pos_of_mul_pos_left (show 0 < bal*Real.log 2 by linarith)
    (Real.log_nonneg one_le_two)
  exact ⟨p,bal_exists p⟩

/-- Convergence in the mean gives convergence in probability. -/
lemma mean_prob {F : ℕ → (ℤ → Bool) → ℝ} (h0 : ∀ n, ∀ᵐ x ∂nu, 0 ≤ F n x) (hi : ∀ n, Integrable (F n) nu)
    (t : Tendsto (fun n => ∫ x, F n x ∂nu) atTop (𝓝 0)) {ε : ℝ} (e : 0 < ε) :
    Tendsto (fun n => nu.real {x | ε ≤ F n x}) atTop (𝓝 0) := by
  have t := t.div_const ε
  rw [zero_div] at t
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) t
  rw [le_div_iff₀' e]
  exact mul_meas_ge_le_integral_of_nonneg (h0 n) (hi n) ε

/-- log(L_{n+⌈θn⌉}/L_n)/n → αθ in the mean. -/
lemma growth_l1 {θ : ℝ} (h0 : 0 ≤ θ) : Tendsto (fun n : ℕ =>
    ∫ x, |Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)/n-gam*θ| ∂nu) atTop (𝓝 0) := by
  have l2 := Real.log_nonneg (one_le_two (α := ℝ))
  have g0 := gam_pos.le
  rw [← integral_zero (ℤ → Bool) ℝ (μ := nu)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (θ+2)*Real.log 2+gam*θ)
    (fun n => (continuous_abs.measurable.comp ((((measurable_ln _).div (measurable_ln n)).log.div_const
      _).sub_const _)).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_Xs nu_mem] with x hx
    obtain ⟨a,b⟩ := log_div_bounds (Nat.le_add_right n ⌈θ*n⌉₊) hx
    have n0 := Nat.cast_nonneg (α := ℝ) n
    have c : Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)/n ≤ (θ+2)*Real.log 2 := by
      refine div_le_of_le_mul₀ n0 (by positivity) (b.trans ?_)
      have := mul_le_mul_of_nonneg_right (ceil_bound h0 n) l2
      linarith
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg a n0),abs_of_nonneg (mul_nonneg g0 h0)]
    linarith
  · filter_upwards [five_ten] with x g
    have c := (tendsto_nat_ceil_mul_div_atTop h0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have u : Tendsto (fun n : ℕ => Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)/n-gam*((⌈θ*(n:ℝ)⌉₊:ℝ)/n))
        atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε e => ?_
      filter_upwards [g (θ+2) (ε/2) (half_pos e),eventually_gt_atTop 0] with n u z
      have z : (0:ℝ) < n := Nat.cast_pos.2 z
      have := u _ (Nat.le_add_right n ⌈θ*n⌉₊) (ceil_bound h0 n)
      rw [show (((n+⌈θ*n⌉₊:ℕ):ℝ)-n) = ⌈θ*n⌉₊ by push_cast; ring] at this
      rw [Real.dist_eq,sub_zero,← mul_div_assoc,← sub_div,abs_div,abs_of_pos z]
      exact ((div_le_iff₀ z).2 this).trans_lt (half_lt_self e)
    have v := ((u.add (c.const_mul gam)).sub_const (gam*θ)).abs
    rw [zero_add,sub_self,abs_zero] at v
    exact v.congr fun n => by simp only [Function.comp]; congr 1; ring

/-- **Remark 4**: if 𝔟 = 0, then (1/n)log N(n,⌈θn⌉) → αθ, in the mean and in probability. -/
theorem copies_zero (h : bal = 0) {θ : ℝ} (h0 : 0 ≤ θ) :
    Tendsto (fun n : ℕ => ∫ x, |Real.log (NN n (n+⌈θ*n⌉₊) x)/n-gam*θ| ∂nu) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => nu.real {x | ε ≤ |Real.log (NN n (n+⌈θ*n⌉₊) x)/n-gam*θ|})
      atTop (𝓝 0) := by
  have i (n : ℕ) : Integrable (fun x => |Real.log (NN n (n+⌈θ*n⌉₊) x)/n-gam*θ|) nu :=
    (((logN_int (Nat.le_add_right n _)).div_const _).sub (integrable_const _)).abs
  have j (n : ℕ) : Integrable (fun x => |Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)/n-gam*θ|) nu :=
    (((lr_int (Nat.le_add_right n _)).div_const _).sub (integrable_const _)).abs
  have a : Tendsto (fun n : ℕ => ∫ x, |Real.log (NN n (n+⌈θ*n⌉₊) x)/n-gam*θ| ∂nu) atTop (𝓝 0) := by
    have t := proposition_six.2.2.2.2.2.add (growth_l1 h0)
    rw [h,zero_mul,zero_add] at t
    refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) t
    have le := Nat.le_add_right n ⌈θ*n⌉₊
    refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right (theorem_one_a le)
      (Nat.cast_nonneg n)) _)
    rw [copies_eq le,← integral_sub (lr_int le) (logN_int le),← integral_div]
    have w : Integrable (fun x => (Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)-Real.log (NN n (n+⌈θ*n⌉₊) x))/n) nu :=
      ((lr_int le).sub (logN_int le)).div_const _
    rw [← integral_add w (j n)]
    refine integral_mono_ae (i n) (w.add (j n))
      ((ae_Xs nu_mem).mono fun x hx => ?_)
    have b := div_nonneg (sub_nonneg.2 (logN_bounds le hx).2) (Nat.cast_nonneg (α := ℝ) n)
    have c := abs_add_le (Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)/n-gam*θ)
      (-((Real.log (ln (n+⌈θ*n⌉₊) x/ln n x)-Real.log (NN n (n+⌈θ*n⌉₊) x))/n))
    rw [abs_neg,abs_of_nonneg b] at c
    refine le_trans (le_of_eq (congrArg _ ?_)) (c.trans (le_of_eq (add_comm _ _)))
    ring
  exact ⟨a,fun ε e => mean_prob (fun n => .of_forall fun x => abs_nonneg _) i a e⟩

end Kol.Sr
#print axioms Kol.Sr.copies_eq
#print axioms Kol.Sr.copies_exists
#print axioms Kol.Sr.copies_zero
