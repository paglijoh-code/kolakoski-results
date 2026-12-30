import SrUniq
import OdMain

/-! short-returns: Theorem U(b), Corollary U and Corollary 7(b). In nats: the constant α of the note
is `gam`/log 2. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- **(5.10)**, almost surely: log(L_k/L_n) = γ(k−n)+o(n), uniformly for n ≤ k ≤ Cn. -/
theorem five_ten : ∀ᵐ x ∂nu, ∀ C ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → k ≤ C*n →
    |Real.log (ln k x/ln n x)-gam*((k:ℝ)-n)| ≤ ε*n := by
  filter_upwards [growth,ae_Xs nu_mem] with x g hx C ε e
  have c := abs_nonneg C
  have d : 0 < ε/(|C|+1) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 g _ d).and (eventually_gt_atTop 0))
  refine eventually_atTop.2 ⟨N,fun n a k b f => ?_⟩
  have key (m : ℕ) (h : N ≤ m) : |Real.log (ln m x)-gam*m| ≤ ε/(|C|+1)*m := by
    obtain ⟨u,v⟩ := hN m h
    have v : (0:ℝ) < m := Nat.cast_pos.2 v
    rw [Real.dist_eq] at u
    have : Real.log (ln m x)-gam*m = (Real.log (ln m x)/m-gam)*m := by field_simp
    rw [this,abs_mul,abs_of_pos v]
    exact mul_le_mul_of_nonneg_right u.le v.le
  have u := key k (a.trans b)
  have v := key n a
  rw [Real.log_div (ln_pos _ hx).ne' (ln_pos _ hx).ne',
    show Real.log (ln k x)-Real.log (ln n x)-gam*((k:ℝ)-n) =
      (Real.log (ln k x)-gam*k)-(Real.log (ln n x)-gam*n) by ring]
  refine (abs_sub _ _).trans ((add_le_add u v).trans ?_)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have f : (k:ℝ) ≤ |C| * n := f.trans (mul_le_mul_of_nonneg_right (le_abs_self C) n0)
  calc _ = ε/(|C|+1)*(k+n) := by ring
    _ ≤ ε/(|C|+1)*((|C|+1)*n) := mul_le_mul_of_nonneg_left (by linarith) d.le
    _ = ε*n := by field_simp

lemma measurable_lnk {k : (ℤ → Bool) → ℕ} (h : Measurable k) : Measurable fun x => ln (k x) x := by
  have : Measurable fun q : (ℤ → Bool) × ℕ => ln q.2 q.1 :=
    measurable_from_prod_countable_left fun m => measurable_ln m
  exact this.comp (measurable_id.prodMk h)

lemma log_div_bounds {n k : ℕ} (h : n ≤ k) (hx : x ∈ Xs) :
    0 ≤ Real.log (ln k x/ln n x) ∧ Real.log (ln k x/ln n x) ≤ k*Real.log 2 := by
  have t := tile_le h hx
  constructor
  · refine Real.log_nonneg ((one_le_div (ln_pos n hx)).2 ?_)
    unfold ln; exact_mod_cast (by omega : th n x-tl n x ≤ th k x-tl k x)
  · rw [Real.log_div (ln_pos _ hx).ne' (ln_pos _ hx).ne']
    linarith [(log_ln_bounds k hx).2,(log_ln_bounds n hx).1]

/-- The growth up to a random height. No independence is needed. -/
theorem random_height {k : ℕ → (ℤ → Bool) → ℕ} (hk : ∀ n, Measurable (k n)) {C : ℝ}
    (h : ∀ n, ∀ x ∈ Xs, n ≤ k n x ∧ (k n x : ℝ) ≤ C*n) :
    Tendsto (fun n : ℕ => (∫ x, Real.log (ln (k n x) x/ln n x) ∂nu-gam*∫ x, ((k n x:ℝ)-n) ∂nu)/n)
      atTop (𝓝 0) := by
  have l2 := Real.log_nonneg (one_le_two (α := ℝ))
  have g0 := gam_pos.le
  have b (n : ℕ) : ∀ᵐ x ∂nu, |Real.log (ln (k n x) x/ln n x)| ≤ C*n*Real.log 2 := (ae_Xs nu_mem).mono
    fun x hx => by
      obtain ⟨a,b⟩ := log_div_bounds (h n x hx).1 hx
      rw [abs_of_nonneg a]; exact b.trans (mul_le_mul_of_nonneg_right (h n x hx).2 l2)
  have c (n : ℕ) : ∀ᵐ x ∂nu, |(k n x:ℝ)-n| ≤ C*n := (ae_Xs nu_mem).mono fun x hx => by
    obtain ⟨a,b⟩ := h n x hx
    have : (n:ℝ) ≤ k n x := Nat.cast_le.2 a
    rw [abs_of_nonneg (by linarith)]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have m1 (n : ℕ) : Measurable fun x => Real.log (ln (k n x) x/ln n x) :=
    ((measurable_lnk (hk n)).div (measurable_ln n)).log
  have m2 (n : ℕ) : Measurable fun x => (k n x:ℝ)-n :=
    (measurable_from_nat.comp (hk n)).sub_const _
  have i1 (n : ℕ) : Integrable (fun x => Real.log (ln (k n x) x/ln n x)) nu :=
    .of_bound (m1 n).aestronglyMeasurable _ (b n)
  have i2 (n : ℕ) : Integrable (fun x => (k n x:ℝ)-n) nu := .of_bound (m2 n).aestronglyMeasurable _ (c n)
  have e (n : ℕ) : (∫ x, Real.log (ln (k n x) x/ln n x) ∂nu-gam*∫ x, ((k n x:ℝ)-n) ∂nu)/n =
      ∫ x, (Real.log (ln (k n x) x/ln n x)-gam*((k n x:ℝ)-n))/n ∂nu := by
    rw [integral_div,integral_sub (i1 n) ((i2 n).const_mul _),integral_const_mul]
  simp only [e]
  rw [← integral_zero (ℤ → Bool) ℝ (μ := nu)]
  refine tendsto_integral_of_dominated_convergence (fun _ => |C| * Real.log 2+gam*|C|)
    (fun n => (((m1 n).sub ((m2 n).const_mul _)).div_const _).aestronglyMeasurable) (integrable_const _)
    (fun n => ?_) ?_
  · filter_upwards [b n,c n] with x u v
    rcases Nat.eq_zero_or_pos n with z | z
    · rw [z,Nat.cast_zero,div_zero,norm_zero]; positivity
    have z : (0:ℝ) < n := Nat.cast_pos.2 z
    rw [Real.norm_eq_abs,abs_div,abs_of_pos z,div_le_iff₀ z]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg g0]
    have w : C*n ≤ |C| * n := mul_le_mul_of_nonneg_right (le_abs_self C) z.le
    have := mul_le_mul_of_nonneg_left (v.trans w) g0
    have := u.trans (mul_le_mul_of_nonneg_right w l2)
    linarith
  · filter_upwards [five_ten,ae_Xs nu_mem] with x g hx
    refine Metric.tendsto_nhds.2 fun ε e => ?_
    filter_upwards [g C (ε/2) (half_pos e),eventually_gt_atTop 0] with n u z
    have z : (0:ℝ) < n := Nat.cast_pos.2 z
    have := u _ (h n x hx).1 (h n x hx).2
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos z]
    exact ((div_le_iff₀ z).2 this).trans_lt (half_lt_self e)

/-- U(n,r): the probability that the n-type of site 0 occurs only once in its (n+r)-cell. -/
noncomputable def UU (n r : ℕ) : ℝ := nu.real {x | Once n (n+r) x}

lemma UU_anti (n : ℕ) : Antitone (UU n) := fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _)
  (measure_mono_ae ((ae_Xs nu_mem).mono fun _ hx o => Once.anti (Nat.add_le_add_left h n) hx o))
lemma UU_bounds (n r : ℕ) : 0 ≤ UU n r ∧ UU n r ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

lemma measurable_kk (n H : ℕ) : Measurable (kk n H) := by
  classical
  unfold kk; exact measurable_findGreatest fun h _ => meas_once n h

/-- 𝔼K = Σ_{r≤R} U(n,r). -/
lemma mean_K (n R : ℕ) : ∫ x, ((kk n (n+R) x:ℝ)-n) ∂nu = ∑ r ∈ Finset.range R, UU n (r+1) := by
  have e : ∀ᵐ x ∂nu, ((kk n (n+R) x:ℝ)-n) =
      ∑ r ∈ Finset.range R, {y | Once n (n+(r+1)) y}.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [ae_Xs nu_mem] with x hx
    obtain ⟨a,b,-,c⟩ := kk_spec (Nat.le_add_right n R) hx
    have : Finset.range (kk n (n+R) x-n) ⊆ Finset.range R := Finset.range_subset_range.2 (by omega)
    have q : ∀ r ∈ Finset.range (kk n (n+R) x-n),
        {y | Once n (n+(r+1)) y}.indicator (fun _ => (1:ℝ)) x = 1 := fun r hr =>
      indicator_of_mem (s := {y | Once n (n+(r+1)) y})
        ((c _ (by have := Finset.mem_range.1 hr; omega)).2 (by have := Finset.mem_range.1 hr; omega)) _
    rw [← Finset.sum_subset this,Finset.sum_congr rfl q,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,Nat.cast_sub a]
    intro r hr hn
    rw [Finset.mem_range] at hr hn
    refine indicator_of_notMem (s := {y | Once n (n+(r+1)) y}) (fun o => hn ?_) _
    have := (c _ (by omega)).1 o; omega
  rw [integral_congr_ae e,integral_finsetSum _ fun r _ => (integrable_const _).indicator (meas_once _ _)]
  exact Finset.sum_congr rfl fun r _ => by
    rw [integral_indicator_const _ (meas_once _ _),smul_eq_mul,mul_one]; rfl

/-- **Theorem U(b)**, the growth. -/
theorem theorem_U_b {R : ℕ → ℕ} {B : ℝ} (hR : ∀ n, (R n:ℝ) ≤ B*n) :
    Tendsto (fun n : ℕ => (∫ x, Real.log (ln (kk n (n+R n) x) x/ln n x) ∂nu-
      gam*∑ r ∈ Finset.range (R n), UU n (r+1))/n) atTop (𝓝 0) := by
  refine (random_height (k := fun n => kk n (n+R n)) (fun n => measurable_kk _ _) (C := 1+B)
    fun n x hx => ?_).congr fun n => by rw [mean_K]
  obtain ⟨a,b,-⟩ := kk_spec (Nat.le_add_right n (R n)) hx
  have : (kk n (n+R n) x:ℝ) ≤ (n+R n : ℕ) := Nat.cast_le.2 b
  push_cast at this
  exact ⟨a,by linarith [hR n]⟩

/-- **Theorem U(b)**, the bound for 𝔟. -/
theorem U_bound {R : ℕ → ℕ} {B : ℝ} (hR : ∀ n, (R n:ℝ) ≤ B*n) {c : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, c*n ≤ ∑ r ∈ Finset.range (R n), UU n (r+1)) : gam*c ≤ bal*Real.log 2 := by
  have t := proposition_six.2.2.2.2.2.sub (theorem_U_b hR)
  rw [sub_zero] at t
  refine ge_of_tendsto_of_frequently t ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨k,p⟩
  have p : (0:ℝ) < n := Nat.cast_pos.2 p
  have a := (theorem_U_a (Nat.le_add_right n (R n))).trans (theorem_one_a (Nat.le_add_right n (R n)))
  have b := mul_le_mul_of_nonneg_left k gam_pos.le
  rw [← sub_div,le_div_iff₀ p]; linarith

lemma limsup_freq {u : ℕ → ℝ} (h : ∀ n, 0 ≤ u n) {c : ℝ} (hc : c < limsup u atTop) :
    ∃ᶠ n in atTop, c < u n :=
  frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le _ (x := 0) h) hc

theorem U_limsup {R : ℕ → ℕ} {B : ℝ} (hR : ∀ n, (R n:ℝ) ≤ B*n) :
    gam*limsup (fun n : ℕ => (∑ r ∈ Finset.range (R n), UU n (r+1))/n) atTop ≤ bal*Real.log 2 := by
  by_contra c
  rw [not_le,← div_lt_iff₀' gam_pos] at c
  obtain ⟨d,a,b⟩ := exists_between c
  have f := limsup_freq (fun n => div_nonneg (Finset.sum_nonneg fun r _ => (UU_bounds n (r+1)).1)
    (Nat.cast_nonneg n)) b
  have := U_bound hR ((f.and_eventually (eventually_gt_atTop 0)).mono fun n h =>
    ((lt_div_iff₀ (Nat.cast_pos.2 h.2)).1 h.1).le)
  rw [div_lt_iff₀' gam_pos] at a
  linarith

/-- **Corollary U(a)** for the height n+⌈θn⌉. -/
theorem corollary_U {θ : ℝ} (h0 : 0 < θ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∃ᶠ n : ℕ in atTop, c ≤ UU n ⌈θ*n⌉₊) : gam*(c*θ) ≤ bal*Real.log 2 := by
  refine U_bound (R := fun n => ⌈θ*n⌉₊) (B := θ+1) (fun n => ?_) (h.mono fun n k => ?_)
  · rcases Nat.eq_zero_or_pos n with z | z
    · simp [z]
    have z : (1:ℝ) ≤ n := Nat.one_le_cast.2 z
    have := Nat.ceil_lt_add_one (show 0 ≤ θ*n by positivity)
    linarith
  · have a : ∑ _r ∈ Finset.range ⌈θ*n⌉₊, c ≤ ∑ r ∈ Finset.range ⌈θ*n⌉₊, UU n (r+1) :=
      Finset.sum_le_sum fun r hr => k.trans (UU_anti n (Finset.mem_range.1 hr))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (θ*n)) hc
    linarith

/-- If 𝔟 > 0, a balanced ergodic law exists. -/
theorem bal_exists (h : 0 < bal) : ∃ η, Gd η ∧ η.map cpl = η := by
  by_contra n
  push Not at n
  have : ∀ᵐ ω ∂nu, ω ∉ {ω | (Kp ω).map cpl = Kp ω} := kp_good.mono fun ω g => n _ g
  exact h.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 this))

/-- **Corollary 7(b)**: 𝔟 > 27/67 makes ν ergodic, and then the letters have frequency 1/2. -/
theorem corollary_seven_b (h : 27/67 < bal) : Ergodic (zsh 1) nu ∧ ∀ᵐ x ∂nu, ∀ s : ℤ, s = 1 ∨ s = -1 →
    Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) :=
  ⟨ergodic_of_bal h,Od.half_frequency ⟨nu_mem,ergodic_of_bal h⟩ nu_cpl⟩

/-- log₂(3/2) ≤ α, in nats, with the decimals of the note. -/
lemma gam_dec : 0.58496*Real.log 2 < gam := by
  have a := gam_ge
  have b := Real.log_two_lt_d9
  have c := Real.log_three_gt_d9
  rw [log_ratio] at a; linarith

theorem corollary_U_ergodic (h : 0.689 ≤ limsup (fun n => UU n n) atTop) : 27/67 < bal := by
  have f := limsup_freq (fun n => (UU_bounds n n).1) (c := 0.68895) (by linarith)
  have := corollary_U (θ := 1) one_pos (c := 0.68895) (by norm_num) (f.mono fun n k => by
    rw [one_mul,Nat.ceil_natCast]; exact k.le)
  have g := gam_dec
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra c
  have := mul_le_mul_of_nonneg_right (not_lt.1 c) l.le
  linarith

theorem corollary_U_exists {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n : ℕ in atTop, c ≤ UU n n) :
    0 < bal ∧ ∃ η, Gd η ∧ η.map cpl = η := by
  have := corollary_U one_pos hc.le (h.mono fun n k => by rwa [one_mul,Nat.ceil_natCast])
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p : 0 < bal := by
    have := mul_pos gam_pos hc
    exact pos_of_mul_pos_left (show 0 < bal*Real.log 2 by linarith) l.le
  exact ⟨p,bal_exists p⟩

/-- **Corollary U(b)**. -/
theorem corollary_U_b (h : bal = 0) {θ : ℝ} (h0 : 0 < θ) :
    Tendsto (fun n : ℕ => UU n ⌈θ*n⌉₊) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  by_contra f
  have := corollary_U h0 e.le ((not_eventually.1 f).mono fun n k => by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (UU_bounds _ _).1] at k; exact not_lt.1 k)
  rw [h,zero_mul] at this
  exact absurd this (not_le.2 (mul_pos gam_pos (mul_pos e h0)))

end Kol.Sr
#print axioms Kol.Sr.theorem_U_b
#print axioms Kol.Sr.U_limsup
#print axioms Kol.Sr.corollary_U_ergodic
#print axioms Kol.Sr.corollary_seven_b
#print axioms Kol.Sr.corollary_U_b
