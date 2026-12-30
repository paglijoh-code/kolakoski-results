import SrPot

/-! short-returns, (6.1): δ < 3.48·10⁻¹⁰ from the 15-row inequality. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.Dk List MeasureTheory Filter Topology
variable {n : ℕ} {K : ℝ}

open Classical in
/-- The indicator of the types that are too short. -/
noncomputable def bad (K : ℝ) (t : List Bool) : ℝ := if Good K t then 0 else 1

lemma bad_nonneg (K : ℝ) (t : List Bool) : 0 ≤ bad K t := by unfold bad; split_ifs <;> norm_num

lemma bad_to (hK : 0 < K) : Tendsto (fun n => EE n (bad K)) atTop (𝓝 0) := by
  have up (n : ℕ) : EE n (bad K) ≤ K*((n:ℝ)*(2/3)^n)+3*K*(2/3)^n := by
    have : ∀ t ∈ KS n, Lty t/(2*3^n)*bad K t ≤ K*(n+3)/(2*3^n) := by
      intro t ht
      have l := mem_KS.1 ht
      unfold bad
      split_ifs with g
      · rw [mul_zero]; positivity
      · unfold Good at g
        rw [mul_one,l] at *
        push_cast at g
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
    rw [card_KS,nsmul_eq_mul,pow_succ]
    push_cast
    rw [div_pow]
    field_simp
  refine squeeze_zero (fun n => ?_) up ?_
  · have := EE_mono (n := n) fun t _ => bad_nonneg K t
    rwa [EE_one] at this
  · have a := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul K
    have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul (3*K)
    simpa using a.add b

/-- The mean of the logarithm of the length. -/
noncomputable def AA (n : ℕ) : ℝ := EE n fun t => Real.log (Lty t)

lemma AA_to : Tendsto (fun n : ℕ => AA n/n) atTop (𝓝 gam) := by
  refine growth_mean.congr fun n => ?_
  rw [AA,EE_law]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  rw [ln_eq n hx]

/-- The potential step in the mean. -/
lemma pot_step (hK : 0 < K) (h : Rows K) (hn : 2 ≤ n) :
    EE (n+1) (fun t => xw t^2)-EE (n+1) Ph ≤
      5/18+2/10000+73/100*(qb/3)-EE n Ph+(2/qb^2+4)*EE n (bad K) := by
  have e : EE (n+1) (fun t => xw t^2)-EE (n+1) Ph = EE (n+1) fun t => xw t^2-Ph t := by
    have := EE_add (n+1) (fun t => xw t^2-Ph t) Ph
    simp only [sub_add_cancel] at this
    linarith
  have r : 5/18+2/10000+73/100*(qb/3)-EE n Ph+(2/qb^2+4)*EE n (bad K) =
      EE n fun t => (5/18+2/10000+73/100*(qb/3)+(2/qb^2+4)*bad K t)+(-1)*Ph t := by
    rw [EE_add,EE_mul,EE_add n (fun _ => _),EE_mul,EE_one]; ring
  rw [e,r,EE_succ]
  refine EE_mono fun t ht => ?_
  have t0 := ks_ne ht
  have z1 := abs_le.1 (zd_le t0)
  have q0 := qb_pos
  have p := Ph_le t
  have zx := zd_xw t0
  by_cases g : Good K t
  · have s := step_good hK h hn ht g
    have x1 : xw t ≤ 1 := by
      have := (good_two hK h hn ht g).1
      have := lpos t0
      rw [xw,div_le_one (by positivity)]
      linarith [abs_nonneg (OO t.dropLast:ℝ)]
    have z2 : |zd t| ≤ qb/3 := by rw [zx]; nlinarith
    have z3 := abs_le.1 z2
    have b : bad K t = 0 := by rw [bad,ite_eq_left g]
    rw [b]
    have := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ 1+zd t)
    have : zd t*(5/18+2/10000-Ph t) ≤ qb/3*(73/100) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul z2 (abs_le.2 ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)
    nlinarith
  · have b : bad K t = 1 := by rw [bad,ite_eq_right g]
    rw [b]
    have u (c : Bool) : xw (t++[c])^2-Ph (t++[c]) ≤ 1/qb^2 := by
      have a := xw_le (t := t++[c]) (by simp)
      have := pow_le_pow_left₀ (xw_nonneg (t++[c])) a 2
      rw [div_pow,one_pow] at this
      linarith [(Ph_le (t++[c])).1]
    have u1 := u false
    have u2 := u true
    have : 0 < 1/qb^2 := by positivity
    have w : ((xw (t++[false])^2-Ph (t++[false]))+(xw (t++[true])^2-Ph (t++[true])))/2 ≤ 1/qb^2 := by
      linarith
    have := mul_le_mul_of_nonneg_left w (by linarith : 0 ≤ 1+zd t)
    have : 2/qb^2 = 2*(1/qb^2) := by ring
    nlinarith

/-- The step of the mean logarithm. -/
lemma log_step (hK : 0 < K) (h : Rows K) (hn : 1 ≤ n) :
    AA (n+2) ≤ AA (n+1)+Real.log (3/2)+(qb/3)^2/2*EE (n+1) (fun t => xw t^2)+(qb/3)^3+
      EE (n+1) (bad K) := by
  have z := EE_zero n (g := fun t => Real.log (Lty t)+Real.log (3/2)+1) fun w hw => by
    rw [Lty_snoc (ks_ne hw),Lty_snoc (ks_ne hw)]
  have r : AA (n+1)+Real.log (3/2)+(qb/3)^2/2*EE (n+1) (fun t => xw t^2)+(qb/3)^3+
      EE (n+1) (bad K) = EE (n+1) fun t => (((Real.log (Lty t)+(Real.log (3/2)+(qb/3)^3))+
        (qb/3)^2/2*xw t^2)+bad K t)+zd t*(Real.log (Lty t)+Real.log (3/2)+1) := by
    rw [EE_add,EE_add,EE_add,EE_add,EE_mul,EE_one,z,AA]; ring
  rw [r,AA,EE_succ]
  refine EE_mono fun t ht => ?_
  have t0 := ks_ne ht
  have z1 := abs_le.1 (zd_le t0)
  have L0 := lpos t0
  have q0 := qb_pos
  have zx := zd_xw t0
  have e : zd t^2 = (qb/3)^2*xw t^2 := by rw [← sq_abs,zx]; ring
  have k := log_two (zd_le t0)
  have w : |zd t|^3 ≤ (qb/3)^3+bad K t := by
    by_cases g : Good K t
    · have x1 : xw t ≤ 1 := by
        have := (good_two hK h (by omega) ht g).1
        rw [xw,div_le_one (by positivity)]
        linarith [abs_nonneg (OO t.dropLast:ℝ)]
      have b : bad K t = 0 := by rw [bad,ite_eq_left g]
      have z2 : |zd t| ≤ qb/3 := by rw [zx]; nlinarith
      rw [b,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) z2 3
    · have b : bad K t = 1 := by rw [bad,ite_eq_right g]
      have : |zd t|^3 ≤ 1 := pow_le_one₀ (abs_nonneg _) ((zd_le t0).trans (by norm_num))
      have : 0 ≤ (qb/3)^3 := by positivity
      rw [b]; linarith
  rw [next_len t0,next_len t0,Real.log_mul (by positivity) (by linarith),
    Real.log_mul (by norm_num) L0.ne']
  rw [e] at k
  linarith

/-- **(6.1)** The growth exponent exceeds log(3/2) by less than 3.48·10⁻¹⁰. -/
theorem delta_of_rows (hK : 0 < K) (h : Rows K) : gam-Real.log (3/2) < 348/1000000000000 := by
  set β : ℝ := (qb/3)^2/2 with hβ
  have b0 : 0 ≤ β := by positivity
  set D : ℝ := Real.log (3/2)+3479/10000000000000 with hD
  have ev : ∀ᶠ n in atTop, β*((2/qb^2+4)*EE n (bad K))+EE (n+1) (bad K) < 1/100000000000000 := by
    have a := bad_to hK
    have b := ((a.const_mul (2/qb^2+4)).const_mul β).add ((tendsto_add_atTop_iff_nat 1).2 a)
    simp only [mul_zero,add_zero] at b
    exact b.eventually_lt_const (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  set M := max N 2 with hM
  have st : ∀ n, M ≤ n → AA (n+2)-β*EE (n+1) Ph ≤ AA (n+1)-β*EE n Ph+D := by
    intro n hn
    have n2 : 2 ≤ n := (le_max_right _ _).trans hn
    have a := hN n ((le_max_left _ _).trans hn)
    have b := mul_le_mul_of_nonneg_left (pot_step hK h n2) b0
    have c := log_step hK h (n := n) (by omega)
    have d : β*(5/18+2/10000+73/100*(qb/3))+(qb/3)^3 ≤ 3478/10000000000000 := by
      rw [hβ,qb]; norm_num
    rw [← hβ] at c
    rw [hD]
    linarith
  have it : ∀ j, AA (M+j+1)-β*EE (M+j) Ph ≤ AA (M+1)-β*EE M Ph+D*j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := st (M+j) (by omega)
      push_cast
      have e : M+(j+1)+1 = M+j+2 := by omega
      rw [e,← add_assoc M j 1]
      linarith
  have ph (n : ℕ) : 0 ≤ EE n Ph ∧ EE n Ph ≤ 73/100 := by
    have a := EE_mono (n := n) fun t _ => (Ph_le t).1
    have b := EE_mono (n := n) fun t _ => (Ph_le t).2
    rw [EE_one] at a b
    exact ⟨a,b⟩
  set C : ℝ := AA (M+1)+β*(73/100)-D*(M+1) with hC
  have fin : ∀ j : ℕ, AA (j+(M+1))/((j+(M+1):ℕ):ℝ) ≤ C/((j+(M+1):ℕ):ℝ)+D := by
    intro j
    have a := it j
    have b := mul_le_mul_of_nonneg_left (ph (M+j)).2 b0
    have c := mul_nonneg b0 (ph M).1
    have p : (0:ℝ) < ((j+(M+1):ℕ):ℝ) := by positivity
    rw [div_add' _ _ _ p.ne',div_le_div_iff_of_pos_right p,show j+(M+1) = M+j+1 by omega,hC]
    push_cast
    linarith
  have l1 := (tendsto_add_atTop_iff_nat (M+1)).2 AA_to
  have l2 := ((tendsto_add_atTop_iff_nat (M+1)).2 (tendsto_const_div_atTop_nhds_zero_nat C)).add_const D
  have := le_of_tendsto_of_tendsto' l1 l2 fin
  rw [zero_add,hD] at this
  linarith

/-- (6.1) under Theorem A of density-bound. -/
theorem delta_of_thmA {B₁ B₂ : ℤ} (h₁ : DB.ThmA 1 B₁) (h₂ : DB.ThmA (-1) B₂) :
    gam-Real.log (3/2) < 348/1000000000000 := by
  obtain ⟨K,hK,h⟩ := rows_of h₁ h₂
  exact delta_of_rows hK h

#print axioms delta_of_thmA
