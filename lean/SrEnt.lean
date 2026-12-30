import SrMean

/-! short-returns, Theorem 1(a) and (5.4), (5.5): the entropy of the n-types inside one tile.

Logarithms are natural here; the statements in bits are obtained by division by log 2. A tile of
height H with law P_H is the H-cell of site 0 of a point with Dekking's law. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law} {τ : Type*}

/-- p_t(v): the share of the sites of the H-cell t of site 0 that lie in n-cells of type v. -/
noncomputable def pt (n H : ℕ) (v : List Bool) (x : ℤ → Bool) : ℝ :=
  tileAvg H ({y | kz n y = v}.indicator fun _ => 1) x
/-- Ent_n(t), in nats, for the H-cell t of site 0. -/
noncomputable def Ent (n H : ℕ) (x : ℤ → Bool) : ℝ := ∑ v ∈ KS n, (pt n H v x).negMulLog
/-- The mean of Ent_n over P_H, in nats. -/
noncomputable def ENT (n H : ℕ) : ℝ := ∫ x, Ent n H x ∂nu

lemma meas_ind (n : ℕ) (v : List Bool) : Measurable ({y | kz n y = v}.indicator fun _ => (1:ℝ)) :=
  measurable_const.indicator (measurableSet_kz_eq n v)
lemma ind_le (n : ℕ) (v : List Bool) (x : ℤ → Bool) : |{y | kz n y = v}.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ {y | kz n y = v}
  · rw [indicator_of_mem h,abs_one]
  · rw [indicator_of_notMem h,abs_zero]; exact zero_le_one

lemma key_down {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) (hy : y ∈ Xs) (k : kz H x = kz H y)
    (t : tl H x = tl H y) : kz n x = kz n y ∧ tl n x = tl n y := by
  obtain ⟨a,b⟩ := (addr_iff_key H hx hy).2 ⟨k,t⟩
  exact (addr_iff_key n hx hy).1 ⟨a,addr_mono h b⟩

/-- The shares depend only on the type of the tile. -/
lemma pt_type {n H : ℕ} (h : n ≤ H) (hx : x ∈ Xs) (hy : y ∈ Xs) (k : kz H x = kz H y) (v : List Bool) :
    pt n H v x = pt n H v y := by
  have lx := ln_int H hx
  have ly := ln_int H hy
  have hl : ln H x = ln H y := by rw [ln_eq H hx,ln_eq H hy,k]
  unfold pt tileAvg
  rw [hl]; congr 1
  refine Finset.sum_bij (fun z _ => z-tl H x+tl H y) (fun z hz => ?_) (fun a _ b _ e => by omega)
    (fun z hz => ⟨z-tl H y+tl H x,?_,by omega⟩) (fun z hz => ?_)
  · rw [Finset.mem_Ico] at *; rw [k] at lx; omega
  · rw [Finset.mem_Ico] at *; rw [k] at lx; omega
  · rw [Finset.mem_Ico] at hz
    have hz' : tl H y ≤ z-tl H x+tl H y ∧ z-tl H x+tl H y < th H y := by rw [k] at lx; omega
    have e := (key_down h (zsh_mem_Xs hx z) (zsh_mem_Xs hy (z-tl H x+tl H y))
      (by rw [kz_zsh H hx hz,kz_zsh H hy hz',k])
      (by rw [(tile_zsh H hx hz).1,(tile_zsh H hy hz').1]; ring)).1
    simp only [indicator,Set.mem_ofPred_eq,e]

/-- Knowledge that is constant on the m-cells and determines their types: the law of the n-type is
the one inside the m-cell. -/
lemma pt_mass (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) {e : (ℤ → Bool) → τ} (he : Fm e)
    (c : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → e (zsh z x) = e x)
    (d : ∀ x ∈ Xs, ∀ y ∈ Xs, e y = e x → kz m y = kz m x) (v : List Bool) (hx : x ∈ Xs) :
    η.real ({y | kz n y = v} ∩ {y | e y = e x}) = pt n m v x*ms η e x := by
  have := MX.prob hη
  have t := integral_tileAvg_mul hη m (φ := {y | kz n y = v}.indicator fun _ => 1)
    (g := {y | e y = e x}.indicator fun _ => 1) (meas_ind n v)
    (measurable_const.indicator (he.meas _)) (M := 1) (N := 1) (ind_le n v)
    (fun y => by
      by_cases h : y ∈ {y | e y = e x}
      · rw [indicator_of_mem h,abs_one]
      · rw [indicator_of_notMem h,abs_zero]; exact zero_le_one)
    (fun y hy z a b => by
      have k := c y hy z a b
      simp only [indicator,Set.mem_ofPred_eq]
      split_ifs with p q q
      · rfl
      · exact absurd (k.symm.trans p) q
      · exact absurd (k.trans q) p
      · rfl)
  have l : ∫ y, tileAvg m ({y | kz n y = v}.indicator fun _ => 1) y*
      {y | e y = e x}.indicator (fun _ => (1:ℝ)) y ∂η = pt n m v x*ms η e x := by
    have : ∫ y, {y | e y = e x}.indicator (fun _ => pt n m v x) y ∂η = pt n m v x*ms η e x := by
      rw [integral_indicator (he.meas _),setIntegral_const,smul_eq_mul,mul_comm]; rfl
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [ae_Xs hη] with y hy
    by_cases k : y ∈ {y | e y = e x}
    · rw [indicator_of_mem k,indicator_of_mem k,mul_one]
      exact pt_type h hy hx (d x hx y hy k) v
    · rw [indicator_of_notMem k,indicator_of_notMem k,mul_zero]
  have r : ∫ y, {y | kz n y = v}.indicator (fun _ => (1:ℝ)) y*{y | e y = e x}.indicator (fun _ => 1) y ∂η =
      η.real ({y | kz n y = v} ∩ {y | e y = e x}) := by
    rw [← integral_indicator_one ((measurableSet_kz_eq n v).inter (he.meas _))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [indicator,Set.mem_ofPred_eq,Set.mem_inter_iff,Pi.one_apply]
    split_ifs <;> simp_all
  rw [← r,← t,l]

lemma Hc_cell (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) {e : (ℤ → Bool) → τ} (he : Fm e)
    (c : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → e (zsh z x) = e x)
    (d : ∀ x ∈ Xs, ∀ y ∈ Xs, e y = e x → kz m y = kz m x) :
    Hc η (kz n) e = ∫ x, -Real.log (pt n m (kz n x) x) ∂η := by
  have := MX.prob hη
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs hη,ms_pos (μ := η) he] with x hx p
  have a : ms η (fun y => (kz n y,e y)) x = pt n m (kz n x) x*ms η e x := by
    rw [← pt_mass hη h he c d (kz n x) hx]
    unfold ms; congr 1; ext y; exact Prod.mk_inj
  rw [a,mul_div_cancel_right₀ _ p.ne']

lemma kz_const (m : ℕ) : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → kz m (zsh z x) = kz m x :=
  fun _ hx _ a b => kz_zsh m hx ⟨a,b⟩

/-- The ratio of masses that gives the share. -/
noncomputable def Rt (η : Law) (n m : ℕ) (v t : List Bool) : ℝ :=
  η.real ({y | kz n y = v} ∩ {y | kz m y = t})/η.real {y | kz m y = t}
lemma pt_eq (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) :
    ∀ᵐ x ∂η, ∀ v, pt n m v x = Rt η n m v (kz m x) := by
  have := MX.prob hη
  filter_upwards [ae_Xs hη,ms_pos (μ := η) (fm_kz m)] with x hx p v
  rw [Rt,pt_mass hη h (fm_kz m) (kz_const m) (fun _ _ _ _ k => k) v hx]
  exact (mul_div_cancel_right₀ _ p.ne').symm

lemma Ent_int (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) : Integrable (Ent n m) η := by
  have := MX.prob hη
  refine ((fm_kz m).integrable fun t => ∑ v ∈ KS n, (Rt η n m v t).negMulLog).congr ?_
  filter_upwards [pt_eq hη h] with x a
  exact Finset.sum_congr rfl fun v _ => by rw [a v]

/-- **(5.5)**, first equality: the mean entropy inside a tile is a conditional entropy. -/
theorem Ent_eq (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) : ∫ x, Ent n m x ∂η = Hc η (kz n) (kz m) := by
  classical
  have := MX.prob hη
  let G (v : List Bool) (x : ℤ → Bool) : ℝ := -Real.log (Rt η n m v (kz m x))
  let I (v : List Bool) : (ℤ → Bool) → ℝ := {y | kz n y = v}.indicator fun _ => 1
  have b (v : List Bool) : ∃ C, ∀ x, |G v x| ≤ C := by
    obtain ⟨C,hC⟩ := ((fm_kz m).fin.image fun t => |-Real.log (Rt η n m v t)|).bddAbove
    exact ⟨C,fun x => hC ⟨kz m x,⟨x,rfl⟩,rfl⟩⟩
  have mG (v : List Bool) : Measurable (G v) := (fm_kz m).measurable fun t => -Real.log (Rt η n m v t)
  have t (v : List Bool) : ∫ x, pt n m v x*G v x ∂η = ∫ x, I v x*G v x ∂η := by
    obtain ⟨C,hC⟩ := b v
    exact integral_tileAvg_mul hη m (meas_ind n v) (mG v) (ind_le n v) hC
      fun x hx z a b => by simp only [G,kz_const m x hx z a b]
  have i1 (v : List Bool) : Integrable (fun x => pt n m v x*G v x) η := by
    refine ((fm_kz m).integrable fun t => Rt η n m v t*-Real.log (Rt η n m v t)).congr ?_
    filter_upwards [pt_eq hη h] with x a; rw [a v]
  have i2 (v : List Bool) : Integrable (fun x => I v x*G v x) η := by
    obtain ⟨C,hC⟩ := b v
    refine .of_bound ((meas_ind n v).mul (mG v)).aestronglyMeasurable (1*C) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (ind_le n v x) (hC x) (abs_nonneg _) zero_le_one
  have a1 : ∫ x, Ent n m x ∂η = ∑ v ∈ KS n, ∫ x, pt n m v x*G v x ∂η := by
    rw [← integral_finsetSum _ fun v _ => i1 v]
    refine integral_congr_ae ?_
    filter_upwards [pt_eq hη h] with x a
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [G]; rw [← a v,Real.negMulLog]; ring
  rw [a1,Finset.sum_congr rfl fun v _ => t v,← integral_finsetSum _ fun v _ => i2 v,
    Hc_cell hη h (fm_kz m) (kz_const m) fun _ _ _ _ k => k]
  refine integral_congr_ae ?_
  filter_upwards [pt_eq hη h] with x a
  change ∑ v ∈ KS n, I v x*G v x = _
  rw [Finset.sum_eq_single_of_mem _ (kz_mem_KS n x)]
  · have : I (kz n x) x = 1 := indicator_of_mem (s := {y | kz n y = kz n x}) rfl _
    rw [this,one_mul,a]
  · intro v _ hv
    have : I v x = 0 := indicator_of_notMem (s := {y | kz n y = v}) (fun k => hv k.symm) _
    rw [this,zero_mul]

lemma fq_pos (hη : η ∈ MX) (n : ℕ) : ∀ᵐ x ∂η, 0 < fq η n (kz n x) := by
  have := MX.prob hη
  filter_upwards [qq_eq hη n,pos_cells (η := η)] with x a b
  have b : 0 < qq η n x := b n
  rw [a] at b
  exact pos_of_mul_pos_right b (aa_nonneg n)

lemma inner_int {f : (ℤ → Bool) → ℝ} (h : Integrable f nu) :
    Integrable (fun ω => ∫ x, f x ∂Kp ω) nu := by
  have hm : MeasurableSpace.invariants (zsh 1) ≤ MeasurableSpace.pi := MeasurableSpace.invariants_le _
  exact integrable_condExp.congr (condExp_ae_eq_integral_condExpKernel hm h)

lemma ph_inner {ω : ℤ → Bool} (s : ∀ᵐ x ∂Kp ω, Kp x = Kp ω) (n : ℕ) :
    ∫ x, ph n x ∂Kp ω = ∫ x, -Real.log (fq (Kp ω) n (kz n x)) ∂Kp ω :=
  integral_congr_ae (s.mono fun x a => by rw [ph,a])

/-- Knowledge with finitely many values can only lower the entropy of the type below A_n. -/
theorem Hc_le_An (n : ℕ) {e : (ℤ → Bool) → τ} (he : Fm e) :
    ∀ᵐ ω ∂nu, Hc (Kp ω) (kz n) e ≤ ∫ x, ph n x ∂Kp ω := by
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  rw [ph_inner s]
  exact cond_gibbs (fm_kz n) he (s := fun v _ => fq (Kp ω) n v) (fun v _ => fq_nonneg n v)
    (kz_mem_KS n) (fun _ => (fq_sum g.1 n).le) (fq_pos g.1 n)

/-- **(5.4)**: H(T_n | Ξ) ≤ A_n. -/
theorem five_four (n : ℕ) : ∫ ω, Hc (Kp ω) (kz n) (fun _ => ()) ∂nu ≤ An n := by
  rw [An,int_comp (ph_int n)]
  refine integral_mono_of_nonneg ?_ (inner_int (ph_int n)) (Hc_le_An n (Fm.const ()))
  filter_upwards [kp_good] with ω g
  have := MX.prob g.1
  exact Hc_nonneg

/-- **Theorem 1(a)**, the bound: the mean entropy inside a tile of any height H ≥ n is at most A_n. -/
theorem theorem_one_a {n H : ℕ} (h : n ≤ H) : ENT n H ≤ An n := by
  rw [ENT,An,int_comp (Ent_int nu_mem h),int_comp (ph_int n)]
  refine integral_mono_ae (inner_int (Ent_int nu_mem h)) (inner_int (ph_int n)) ?_
  filter_upwards [kp_good,Hc_le_An n (fm_kz H)] with ω g a
  exact (Ent_eq g.1 h).trans_le a

/-- The mean over ν is the mean over the law P_H of the types of tiles. -/
theorem tile_law (H : ℕ) (f : List Bool → ℝ) :
    ∫ x, f (kz H x) ∂nu = ∑ t ∈ KS H, Lty t/(2*3^H)*f t := by
  rw [integral_kz]
  exact Finset.sum_congr rfl fun t ht => by rw [nu_kz ht,HH]

/-- **Theorem 1(a)** in bits: 𝔼 Ent_n ≤ A_n with A_n/n → 𝔟, uniformly in H. -/
theorem theorem_one_a_bits : ∃ A : ℕ → ℝ, (∀ n H, n ≤ H → ENT n H/Real.log 2 ≤ A n) ∧
    Tendsto (fun n : ℕ => A n/n) atTop (𝓝 bal) := by
  have l := Real.log_pos one_lt_two
  refine ⟨fun n => An n/Real.log 2,fun n H h => div_le_div_of_nonneg_right (theorem_one_a h) l.le,?_⟩
  have := proposition_six.2.2.2.2.2.div_const (Real.log 2)
  rw [mul_div_cancel_right₀ _ l.ne'] at this
  exact this.congr fun n => div_right_comm _ _ _

/-- **Corollary 7(a)**, the bound. -/
theorem corollary_seven {H : ℕ → ℕ} (hH : ∀ n, n ≤ H n) {c : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, c*n ≤ ENT n (H n)/Real.log 2) : c ≤ bal := by
  obtain ⟨A,a,t⟩ := theorem_one_a_bits
  refine ge_of_tendsto_of_frequently t ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨k,p⟩
  rw [le_div_iff₀ (Nat.cast_pos.2 p)]; exact k.trans (a n _ (hH n))

end Kol.Sr
#print axioms Kol.Sr.theorem_one_a_bits
#print axioms Kol.Sr.corollary_seven
