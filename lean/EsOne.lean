import EsRow
import SrCopy
import SrNine

/-! even-stretches, Theorem 1. F(n,d) = 𝔼_P[q·(3/2)ⁿ/L_n(u)], Jensen's inequality and the bound of the
conditional entropy of the type by A_n. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.Sr (Fm fm_kz log_ln_int ENT NN_pos share_eq kz_const)
variable {x : ℤ → Bool}

lemma kz_take (n d : ℕ) (x : ℤ → Bool) : (kz (n+d) x).take (d+1) = kz d (DD^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [show n+1+d = n+d+1 by omega,kz_succ,List.take_append_of_le_length (by rw [length_kz]; omega),ih,
      Function.iterate_succ_apply]

/-- Y = log(L/(|t|·L_n(u))), natural logarithm. -/
noncomputable def YY (n d : ℕ) (x : ℤ → Bool) : ℝ :=
  Real.log (ln (n+d) x)-Real.log (ln d (DD^[n] x))-Real.log (ln n x)

/-- p: the share of the type of site 0 among the places of the tile of height n+d. -/
noncomputable def pp (n d : ℕ) (x : ℤ → Bool) : ℝ := Sr.pt n (n+d) (kz n x) x
/-- q: its share among the cells. -/
noncomputable def qs (n d : ℕ) (x : ℤ → Bool) : ℝ := qq d (kz (n+d) x) (kz n x)

lemma pp_pos (n d : ℕ) (hx : x ∈ Xs) : 0 < pp n d x := by
  have := NN_pos (Nat.le_add_right n d) hx
  have a := ln_pos n hx
  have b := ln_pos (n+d) hx
  rw [pp,share_eq (Nat.le_add_right n d) hx]; positivity

/-- **(3.1)**: q = p·e^Y. -/
theorem q_eq (n d : ℕ) (hx : x ∈ Xs) : qs n d x = pp n d x*Real.exp (YY n d x) := by
  have a := ln_pos n hx
  have b := ln_pos (n+d) hx
  have c := ln_pos d (it_Xs' n hx)
  have t := three_one n d hx (kz n x)
  rw [kz_take,← ln_eq d (it_Xs' n hx),← ln_eq n hx] at t
  rw [YY,Real.exp_sub,Real.exp_sub,Real.exp_log a,Real.exp_log b,Real.exp_log c,qs,pp]
  field_simp; linarith

lemma it_ln_int (n d : ℕ) : Integrable (fun x => Real.log (ln d (DD^[n] x))) nu := by
  refine .of_bound ((measurable_ln d).comp (measurable_DD.iterate n)).log.aestronglyMeasurable (d*Real.log 2) ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  have b := log_ln_bounds d (it_Xs' n hx)
  rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2

lemma YY_int (n d : ℕ) : Integrable (YY n d) nu :=
  ((log_ln_int (n+d) nu_mem).sub (it_ln_int n d)).sub (log_ln_int n nu_mem)

/-- **The mean of Y** is ℓ_{n+d} − ℓ_d − ℓ_n. -/
theorem YY_mean (n d : ℕ) : ∫ x, YY n d x ∂nu = el (n+d)-el d-el n := by
  have i : Integrable (fun x => Real.log (ln (n+d) x)-Real.log (ln d (DD^[n] x))) nu :=
    (log_ln_int (n+d) nu_mem).sub (it_ln_int n d)
  unfold YY
  rw [integral_sub i (log_ln_int n nu_mem),
    integral_sub (log_ln_int (n+d) nu_mem) (it_ln_int n d),mean_row]; rfl

theorem YY_ge (n d : ℕ) : -rem n ≤ ∫ x, YY n d x ∂nu := by
  have := el_add n d
  rw [YY_mean,rem]; linarith

lemma pp_int (n d : ℕ) : Integrable (fun x => -Real.log (pp n d x)) nu := by
  have := ((fm_kz n).pair (fm_kz (n+d))).integrable (μ := nu) fun p =>
    -Real.log (Sr.Rt nu n (n+d) p.1 p.2)
  refine this.congr ?_
  filter_upwards [Sr.pt_eq nu_mem (Nat.le_add_right n d)] with x h
  rw [pp,h]

/-- 𝔼_P[−log p] ≤ A_n, for every d. -/
theorem pp_mean (n d : ℕ) : ∫ x, -Real.log (pp n d x) ∂nu ≤ Sr.An n := by
  have h := Nat.le_add_right n d
  have a := Sr.Hc_cell nu_mem h (fm_kz (n+d)) (kz_const _) fun _ _ _ _ k => k
  exact (a.symm.trans (Sr.Ent_eq nu_mem h).symm).trans_le (Sr.theorem_one_a h)

/-- Jensen's inequality for the exponential. -/
lemma jensen {f : (ℤ → Bool) → ℝ} (a : Integrable f nu) (b : Integrable (fun x => Real.exp (f x)) nu) :
    Real.exp (∫ x, f x ∂nu) ≤ ∫ x, Real.exp (f x) ∂nu := by
  set m := ∫ x, f x ∂nu with hm
  have c : ∫ x, Real.exp m*(f x+(1-m)) ∂nu = Real.exp m := by
    rw [integral_const_mul,integral_add a (integrable_const _),← hm]; simp
  rw [← c]
  refine integral_mono ((a.add (integrable_const _)).const_mul _) b fun x => ?_
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-m)) (Real.exp_pos m).le
  rw [← Real.exp_add,add_sub_cancel] at this
  change Real.exp m*(f x+(1-m)) ≤ _
  linarith

/-- **Theorem 1**, with the error terms: −log F(n,d) ≤ A_n + 2(ℓ_n − ng) + nD, in nats. -/
theorem one_main (n d : ℕ) : Real.exp (-(Sr.An n+2*rem n+n*Sr.dl)) ≤ FF n d := by
  let f (x : ℤ → Bool) : ℝ := n*Real.log (3/2)-Real.log (ln n x)-(-Real.log (pp n d x))+YY n d x
  have i1 : Integrable (fun x => n*Real.log (3/2)-Real.log (ln n x)) nu :=
    (integrable_const _).sub (log_ln_int n nu_mem)
  have i2 : Integrable (fun x => n*Real.log (3/2)-Real.log (ln n x)-(-Real.log (pp n d x))) nu :=
    i1.sub (pp_int n d)
  have i : Integrable f nu := i2.add (YY_int n d)
  have e : ∀ᵐ x ∂nu, (3/2)^n/ln n x*qq d (kz (n+d) x) (kz n x) = Real.exp (f x) := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have a := ln_pos n hx
    have b := pp_pos n d hx
    change _*qs n d x = _
    simp only [f]
    rw [q_eq n d hx,Real.exp_add,sub_neg_eq_add,Real.exp_add,Real.exp_log b,Real.exp_sub,Real.exp_log a,
      Real.exp_nat_mul,Real.exp_log (by norm_num)]; ring
  have w : Integrable (fun x => (3/2)^n/ln n x*qq d (kz (n+d) x) (kz n x)) nu := by
    refine (((fm_kz n).pair (fm_kz (n+d))).integrable (μ := nu) fun p =>
      (3/2)^n/(Lty p.1:ℝ)*qq d p.2 p.1).congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx; rw [ln_eq n hx]
  have m : -(Sr.An n+2*rem n+n*Sr.dl) ≤ ∫ x, f x ∂nu := by
    have s1 : ∫ x, f x ∂nu = n*Real.log (3/2)-el n-∫ x, -Real.log (pp n d x) ∂nu+∫ x, YY n d x ∂nu := by
      simp only [f]
      rw [integral_add i2 (YY_int n d),integral_sub i1 (pp_int n d),
        integral_sub (integrable_const _) (log_ln_int n nu_mem)]
      simp [el]
    have a := pp_mean n d
    have b := YY_ge n d
    have c : rem n = el n-n*gam := rfl
    rw [s1,Sr.dl]; linarith
  rw [F_site,integral_congr_ae e]
  exact (Real.exp_le_exp.2 m).trans (jensen i (w.congr e))

/-- D = g − log₂(3/2), in bits. -/
noncomputable def D : ℝ := Sr.dl/Real.log 2

lemma two_pow (a : ℝ) (n : ℕ) : (2:ℝ)^(-(a*n)) = Real.exp (-(a*Real.log 2*n)) := by
  rw [Real.rpow_def_of_pos two_pos]; congr 1; ring

/-- **Theorem 1**: F(n,d) ≥ 2^{−(𝔟+D+o(1))n}, uniformly in d ≥ 0. -/
theorem theorem_one {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ d, (2:ℝ)^(-((bal+D+η)*n)) ≤ FF n d := by
  have l := Real.log_pos one_lt_two
  have a : Tendsto (fun n : ℕ => Sr.An n/n+2*(rem n/n)) atTop (𝓝 (bal*Real.log 2+2*0)) :=
    Sr.proposition_six.2.2.2.2.2.add (rem_small.const_mul 2)
  filter_upwards [a.eventually_lt_const (show bal*Real.log 2+2*0 < (bal+η)*Real.log 2 by nlinarith),
    eventually_gt_atTop 0] with n h n0 d
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  refine le_trans ?_ (one_main n d)
  rw [two_pow]
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have : (Sr.An n/n+2*(rem n/n))*n = Sr.An n+2*rem n := by field_simp
  have q := mul_lt_mul_of_pos_right h n0'
  rw [this] at q
  have k : D*Real.log 2 = Sr.dl := div_mul_cancel₀ _ l.ne'
  have : (bal+D+η)*Real.log 2*n = (bal+η)*Real.log 2*n+n*(D*Real.log 2) := by ring
  rw [this,k]; linarith

/-- **Theorem 1(b)**: a bound at one height for infinitely many n gives 𝔟 ≥ c − D. -/
theorem one_b {c : ℝ} (h : ∃ᶠ n : ℕ in atTop, ∃ d, FF n d ≤ (2:ℝ)^(-(c*n))) : c-D ≤ bal := by
  by_contra q
  push Not at q
  obtain ⟨n,⟨⟨d,a⟩,b⟩,n0⟩ := ((h.and_eventually (theorem_one (η := (c-D-bal)/2) (by linarith))).and_eventually
    (eventually_gt_atTop 0)).exists
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  have := (Real.rpow_le_rpow_left_iff one_lt_two).1 ((b d).trans a)
  nlinarith

/-- **Theorem 1(a)**: if F(n,d) ≤ 2^{−0.402n} for infinitely many n, each with some d, then Dekking's law
is ergodic, and almost every sequence has the frequency 1/2 of both letters, in both directions. -/
theorem one_a (h : ∃ᶠ n : ℕ in atTop, ∃ d, FF n d ≤ (2:ℝ)^(-(0.402*(n:ℝ)))) : Ergodic (zsh 1) nu ∧
    ∀ᵐ x ∂nu, ∀ s : ℤ, s = 1 ∨ s = -1 → Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have a := one_b h
  have b : D < 1.76/10^4 := D_hand
  have e : Ergodic (zsh 1) nu := by
    by_contra q
    have := theorem_b q
    norm_num at a b; linarith
  exact ⟨e,Od.half_frequency ⟨nu_mem,e⟩ nu_cpl⟩

/-- **Theorem 1(b), by hand**: any c ≥ 1.76·10⁻⁴ gives smooth sequences with frequency exactly 1/2. -/
theorem one_b_hand {c : ℝ} (hc : 1.76/10^4 ≤ c) (h : ∃ᶠ n : ℕ in atTop, ∃ d, FF n d ≤ (2:ℝ)^(-(c*n))) :
    0 < bal ∧ ∃ x ∈ Xs, ∀ s : ℤ, s = 1 ∨ s = -1 → Tendsto (fun n : ℕ => birkhoffAverage ℝ (zsh s)
      ({x : ℤ → Bool | x 0 = true}.indicator fun _ => (1:ℝ)) n x) atTop (𝓝 (1/2)) := by
  have a := one_b h
  have b : D < 1.76/10^4 := D_hand
  have p : 0 < bal := by linarith
  exact ⟨p,(Sr.half_of_bal p).2⟩

/-- If ν is not ergodic, F(n,d) > 2^{−0.402n} for all large n and all d. -/
theorem one_not (h : ¬ Ergodic (zsh 1) nu) :
    ∀ᶠ n : ℕ in atTop, ∀ d, (2:ℝ)^(-(0.402*(n:ℝ))) < FF n d := by
  by_contra q
  refine h (one_a ?_).1
  rw [not_eventually] at q
  exact q.mono fun n a => by push Not at a; exact a

end Kol.Es
#print axioms Kol.Es.theorem_one
#print axioms Kol.Es.one_a
#print axioms Kol.Es.one_b_hand
