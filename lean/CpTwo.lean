import CpLow

/-! two-copies, Theorem 2: o(n) ≥ n^(−1.021) for all large n, and o(m) ≥ m^(−0.475) for some m between
n/1024 and n^2.2, for all large n. -/
namespace Kol.Cp
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology

lemma pow_rp {x y : ℝ} (hy : 0 ≤ y) {n m : ℕ} (hn : n ≠ 0) (h : x^n ≤ y^m) : x ≤ y^((m:ℝ)/n) := by
  refine le_of_pow_le_pow_left₀ hn (Real.rpow_nonneg hy _) (h.trans_eq ?_)
  rw [← Real.rpow_natCast (y^((m:ℝ)/n)),← Real.rpow_mul hy,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn),Real.rpow_natCast]

lemma valsum_le (w : List Bool) : valsum w ≤ 2*w.length := by
  rw [Kol.valsum_eq]; have := List.count_le_length (a := true) (l := w); omega

lemma valsum_pos {w : List Bool} (h : 0 < w.length) : 0 < valsum w := by
  rw [Kol.valsum_eq]; omega

/-- A geometric double sum. -/
lemma geo {a b : ℝ} (ha : 0 ≤ a) (hb : 5/4 ≤ b) (hab : a ≤ 4/5*b) (K : ℕ) :
    ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), a^f*b^g ≤ 25*b^K := by
  have b0 : 0 < b := by linarith
  have s (n : ℕ) : ∑ g ∈ Finset.range (n+1), b^g ≤ 5*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have : 0 < b^n := by positivity
      nlinarith
  have t (n : ℕ) : ∑ f ∈ Finset.range n, (4/5:ℝ)^f ≤ 5-5*(4/5)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; linarith
  calc _ ≤ ∑ f ∈ Finset.range (K+1), 5*b^K*(4/5)^f := by
        refine Finset.sum_le_sum fun f hf => ?_
        have hf := Finset.mem_range.1 hf
        rw [← Finset.mul_sum,show K+1-f = K-f+1 by omega]
        have e : b^K = b^f*b^(K-f) := by rw [← pow_add]; congr 1; omega
        calc a^f*∑ g ∈ Finset.range (K-f+1), b^g ≤ (4/5*b)^f*(5*b^(K-f)) :=
              mul_le_mul (pow_le_pow_left₀ ha hab f) (s _)
                (Finset.sum_nonneg fun g _ => by positivity) (by positivity)
          _ = _ := by rw [e,mul_pow]; ring
    _ ≤ 5*b^K*5 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((t _).trans ?_) (by positivity)
        have : (0:ℝ) < (4/5)^(K+1) := by positivity
        linarith
    _ = _ := by ring

/-- If 𝔟 = 0, the next copy comes before n^1.0001 with probability at least ½, for all large n. -/
lemma early (h : ¬ 0 < bal) : ∀ᶠ n : ℕ in atTop, 1/2 ≤ nu.real {x | 0 < nx n x ∧ (nx n x:ℝ) ≤ (n:ℝ)^(1.0001:ℝ)} := by
  have := MX.prob nu_mem
  have b0 : bal = 0 := le_antisymm (not_lt.1 h) measureReal_nonneg
  have c1 : Dk.chip ≤ 1 := by have := Dk.theorem_81.2.2.2; rwa [b0,zero_mul,zero_div,add_zero] at this
  let B (N : ℕ) : Set (ℤ → Bool) := {x | ∀ n, N ≤ n → 0 < nx n x ∧ (nx n x:ℝ) ≤ (n:ℝ)^(1.0001:ℝ)}
  have mB : Monotone B := fun a b l x hx n hn => hx n (l.trans hn)
  have full : ∀ᵐ x ∂nu, x ∈ ⋃ N, B N := by
    filter_upwards [Dk.theorem_81.1,ae_all_iff.2 nx_le_tn,ae_all_iff.2 fun n => nx_pos (n := n)] with x a t p
    have u := a.2.2.1.1 (1/10000) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (u.and (eventually_ge_atTop 2))
    refine mem_iUnion.2 ⟨N,fun n hn => ⟨(p n).1,?_⟩⟩
    obtain ⟨q,n2⟩ := hN n hn
    have n1 : (1:ℝ) < n := by exact_mod_cast n2
    have l0 := Real.log_pos n1
    have T0 : (0:ℝ) < Dk.tn n x := by exact_mod_cast (p n).1.trans_le (t n)
    refine (Nat.cast_le.2 (t n)).trans ?_
    rw [div_lt_iff₀ l0] at q
    rw [← Real.log_le_log_iff T0 (by positivity),Real.log_rpow (by linarith)]
    nlinarith
  have lim := tendsto_measure_iUnion_atTop (μ := nu) mB
  have one : nu (⋃ N, B N) = 1 := by
    have e : (⋃ N, B N) =ᵐ[nu] (univ : Set (ℤ → Bool)) := by
      filter_upwards [full] with x hx; exact iff_of_true hx trivial
    rw [measure_congr e]; exact measure_univ
  rw [one] at lim
  have hf : ENNReal.ofReal (1/2) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  obtain ⟨N,hN⟩ := (lim.eventually (lt_mem_nhds hf)).exists
  filter_upwards [eventually_ge_atTop N] with n hn
  refine le_trans ?_ (measureReal_mono (s₁ := B N) fun x hx => hx n hn)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hN.le

/-- Lemma L with the number of rounds that the return time allows. -/
lemma core (h : ¬ 0 < bal) : ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (2:ℝ)^K ≤ 2*(n:ℝ)^(1.0001:ℝ) ∧
    1/200 ≤ ∑ f ∈ Finset.range (K+1), ∑ g ∈ Finset.range (K+1-f), (6/5)^f*(4.5/2.218)^g*om (mfg n f g) := by
  have := MX.prob nu_mem
  filter_upwards [early h,eventually_ge_atTop 40] with n e n4
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨j,j1,j2⟩ := exists_nat_pow_near (Real.one_le_rpow n1 (show (0:ℝ) ≤ 1.0001 by norm_num))
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨j+1,by rw [pow_succ]; linarith,?_⟩
  refine le_trans ?_ (lemma_l (j+1) n n4)
  have : nu.real {x | 0 < nx n x ∧ (nx n x:ℝ) ≤ (n:ℝ)^(1.0001:ℝ)} ≤ nu.real {x | Good (j+1) (gapw n x)} := by
    refine measureReal_mono fun x ⟨a,b⟩ => Or.inr fun d => ?_
    have l : (gapw n x).length = nx n x := length_wd _ _ _
    have p := Nat.le_of_dvd (valsum_pos (by rwa [l])) d
    have q := p.trans (valsum_le _)
    rw [l] at q
    have q : (2:ℝ)^(j+1+1) ≤ 2*nx n x := by exact_mod_cast q
    rw [pow_succ] at q
    linarith
  linarith

lemma mfg_le (n f g : ℕ) : (mfg n f g:ℝ) ≤ (n:ℝ)/256*(5/4)^f*2.218^g := Nat.floor_le (by positivity)

lemma om_pos_big {c e : ℝ} (hc : 0 < c) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-e) ≤ c :=
  (((tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc)).mono
    fun _ h => h.le

set_option exponentiation.threshold 6000 in
lemma beta_le : (4.5/2.218:ℝ) ≤ 2^(1.0208:ℝ) := by
  have := pow_rp (x := 4.5/2.218) (y := 2) (by norm_num) (n := 625) (m := 638) (by norm_num)
    (by rw [show (4.5/2.218:ℝ) = 2250/1109 by norm_num,div_pow,div_le_iff₀ (by positivity)]; norm_num)
  norm_num at this ⊢; exact this

/-- **Theorem 2(a).** -/
theorem two_a : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1.021:ℝ) ≤ om n := by
  by_cases h : 0 < bal
  · filter_upwards [om_pos_big (half_pos h) (show (0:ℝ) < 1.021 by norm_num)] with n a
    exact a.trans (om_ge n)
  have t : Tendsto (fun n : ℕ => 256*n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  set D : ℝ := (2*256^(1.0001:ℝ))^(1.0208:ℝ)
  have D0 : 0 < D := by positivity
  filter_upwards [t.eventually (core h),eventually_ge_atTop 1,om_pos_big (c := 1/(5000*D))
    (e := 1.021-1.0001*1.0208) (by positivity) (by norm_num)] with n ⟨K,a,b⟩ n1 q
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have o := om_nonneg n
  have s : 1/200 ≤ 25*(4.5/2.218)^K*om n := by
    refine b.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (geo (a := 6/5) (b := 4.5/2.218) (by norm_num)
      (by norm_num) (by norm_num) K) o))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (om_anti ?_) (by positivity)
    have := mfg_ge (256*n) f g
    omega
  have p : (4.5/2.218:ℝ)^K ≤ D*(n:ℝ)^(1.0001*1.0208:ℝ) := by
    calc _ ≤ ((2:ℝ)^(1.0208:ℝ))^K := pow_le_pow_left₀ (by norm_num) beta_le K
      _ = ((2:ℝ)^K)^(1.0208:ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]
      _ ≤ (2*((256*n:ℕ):ℝ)^(1.0001:ℝ))^(1.0208:ℝ) := Real.rpow_le_rpow (by positivity) a (by norm_num)
      _ = _ := by
        rw [Nat.cast_mul,Real.mul_rpow (by norm_num) n0.le,← mul_assoc,Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul n0.le]; rfl
  have r : 1/200 ≤ 25*(D*(n:ℝ)^(1.0001*1.0208:ℝ))*om n :=
    s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num)) o)
  have e : (n:ℝ)^(-1.021:ℝ) = (n:ℝ)^(-(1.021-1.0001*1.0208):ℝ)*(n:ℝ)^(-(1.0001*1.0208):ℝ) := by
    rw [← Real.rpow_add n0]; congr 1; norm_num
  have z : (n:ℝ)^(-(1.0001*1.0208):ℝ)*(n:ℝ)^(1.0001*1.0208:ℝ) = 1 := by
    rw [← Real.rpow_add n0,neg_add_cancel,Real.rpow_zero]
  have w : (0:ℝ) < (n:ℝ)^(-(1.0001*1.0208):ℝ) := by positivity
  rw [e]
  calc _ ≤ 1/(5000*D)*(n:ℝ)^(-(1.0001*1.0208):ℝ) := mul_le_mul_of_nonneg_right q w.le
    _ ≤ 1/(5000*D)*(n:ℝ)^(-(1.0001*1.0208):ℝ)*(5000*D*(n:ℝ)^(1.0001*1.0208:ℝ)*om n) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    _ = (1/(5000*D)*(5000*D))*((n:ℝ)^(-(1.0001*1.0208):ℝ)*(n:ℝ)^(1.0001*1.0208:ℝ))*om n := by ring
    _ = om n := by rw [z,one_div_mul_cancel (by positivity)]; ring

set_option exponentiation.threshold 6000 in
/-- (4.5/ψ)·ψ^(−0.475) is less than 2^0.4748. -/
lemma beta_psi : (4.5/2.218:ℝ)*(2.218:ℝ)^(-0.475:ℝ) ≤ 2^(0.4748:ℝ) := by
  have h : ((4.5/2.218:ℝ)*(2.218:ℝ)^(-0.475:ℝ))^5000 ≤ 2^2374 := by
    have e : ((2.218:ℝ)^(-0.475:ℝ))^5000 = (2.218^2375)⁻¹ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_natCast,← Real.rpow_neg (by norm_num)]
      congr 1; norm_num
    rw [mul_pow,e,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      show (4.5/2.218:ℝ) = 2250/1109 by norm_num,show (2.218:ℝ) = 1109/500 by norm_num,
      div_pow,div_pow,div_le_iff₀ (by positivity),mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    norm_num
  have := pow_rp (y := 2) (by norm_num) (n := 5000) (by norm_num) h
  norm_num at this ⊢; exact this

lemma alpha_le : (6/5:ℝ)*(5/4:ℝ)^(-0.475:ℝ) ≤ 11/10 := by
  have h := pow_rp (x := 12/11) (y := 5/4) (by norm_num) (n := 40) (m := 19) (by norm_num) (by norm_num)
  have e : ((19:ℕ):ℝ)/(40:ℕ) = 0.475 := by norm_num
  rw [e] at h
  rw [Real.rpow_neg (by norm_num),← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

lemma two_ge : (11/8:ℝ) ≤ 2^(0.4748:ℝ) := by
  have h := pow_rp (x := 11/8) (y := 2) (by norm_num) (n := 100) (m := 47) (by norm_num) (by norm_num)
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

lemma psi_le : (2.218:ℝ) ≤ 2^(1.15:ℝ) := by
  have h := pow_rp (x := 2.218) (y := 2) (by norm_num) (n := 20) (m := 23) (by norm_num) (by norm_num)
  norm_num at h ⊢; exact h

lemma pow_swap {x : ℝ} (hx : 0 ≤ x) (s : ℝ) (K : ℕ) : (x^s)^K = (x^K)^s := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx,mul_comm,Real.rpow_mul hx,Real.rpow_natCast]

/-- The lengths m_{f,g} are at most n^2.2. -/
lemma mfg_up {n K f g : ℕ} (n1 : 1 ≤ n) (a : (2:ℝ)^K ≤ 2*(n:ℝ)^(1.0001:ℝ)) (l : f+g ≤ K) :
    (mfg n f g:ℝ) ≤ (n:ℝ)^(2.2:ℝ) := by
  have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0:ℝ) < n := by linarith
  have u : (5/4:ℝ)^f*2.218^g ≤ 4*(n:ℝ)^(1.0001*1.15:ℝ) := by
    calc _ ≤ (2.218:ℝ)^f*2.218^g :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) f) (by positivity)
      _ = 2.218^(f+g) := (pow_add _ _ _).symm
      _ ≤ 2.218^K := pow_le_pow_right₀ (by norm_num) l
      _ ≤ ((2:ℝ)^(1.15:ℝ))^K := pow_le_pow_left₀ (by norm_num) psi_le K
      _ = ((2:ℝ)^K)^(1.15:ℝ) := pow_swap (by norm_num) _ _
      _ ≤ (2*(n:ℝ)^(1.0001:ℝ))^(1.15:ℝ) := Real.rpow_le_rpow (by positivity) a (by norm_num)
      _ = 2^(1.15:ℝ)*(n:ℝ)^(1.0001*1.15:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul n0.le]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (1.15:ℝ) ≤ 2 by norm_num)).trans ?_
        norm_num
  calc _ ≤ (n:ℝ)/256*(5/4)^f*2.218^g := mfg_le n f g
    _ = (n:ℝ)/256*((5/4)^f*2.218^g) := by ring
    _ ≤ (n:ℝ)/256*(4*(n:ℝ)^(1.0001*1.15:ℝ)) := mul_le_mul_of_nonneg_left u (by positivity)
    _ ≤ (n:ℝ)*(n:ℝ)^(1.0001*1.15:ℝ) := by
      have : 0 ≤ (n:ℝ)*(n:ℝ)^(1.0001*1.15:ℝ) := by positivity
      linarith
    _ = (n:ℝ)^(1+1.0001*1.15:ℝ) := by rw [Real.rpow_add n0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le n1' (by norm_num)

lemma mfg_low {n : ℕ} (hn : 512 ≤ n) (f g : ℕ) : (n:ℝ)/512*((5/4)^f*2.218^g) ≤ mfg n f g := by
  have n5 : (512:ℝ) ≤ n := by exact_mod_cast hn
  have a : (1:ℝ) ≤ (5/4)^f*2.218^g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have b := Nat.lt_floor_add_one ((n:ℝ)/256*(5/4)^f*2.218^g)
  change _ < (mfg n f g:ℝ)+1 at b
  nlinarith

/-- **Theorem 2(b).** -/
theorem two_b : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (n:ℝ)/1024 ≤ m ∧ (m:ℝ) ≤ (n:ℝ)^(2.2:ℝ) ∧
    (m:ℝ)^(-0.475:ℝ) ≤ om m := by
  by_cases h : 0 < bal
  · filter_upwards [om_pos_big (half_pos h) (show (0:ℝ) < 0.475 by norm_num),eventually_ge_atTop 1] with n a n1
    have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
    refine ⟨n,by linarith,?_,a.trans (om_ge n)⟩
    exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le n1' (by norm_num))
  set D : ℝ := 512^(0.475:ℝ)*2^(0.4748:ℝ)
  have D0 : 0 < D := by positivity
  filter_upwards [core h,eventually_ge_atTop 512,om_pos_big (c := 1/(10000*D))
    (e := 0.475-1.0001*0.4748) (by positivity) (by norm_num)] with n ⟨K,a,b⟩ n5 q
  have n1 : 1 ≤ n := by omega
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  by_contra c
  push Not at c
  have s : 1/200 ≤ ((n:ℝ)/512)^(-0.475:ℝ)*(25*((2:ℝ)^(0.4748:ℝ))^K) := by
    refine b.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (geo (a := 11/10) (b := 2^(0.4748:ℝ)) (by norm_num)
      (by linarith [two_ge]) (by linarith [two_ge]) K) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hf := Finset.mem_range.1 hf
    have hg := Finset.mem_range.1 hg
    have l := mfg_low n5 f g
    have a1 : (1:ℝ) ≤ (5/4)^f*2.218^g :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have low : (n:ℝ)/1024 ≤ mfg n f g := by
      refine le_trans ?_ l
      nlinarith
    have o := c _ low (mfg_up n1 a (by omega))
    have o' : om (mfg n f g) ≤ ((n:ℝ)/512)^(-0.475:ℝ)*(((5/4:ℝ)^(-0.475:ℝ))^f*((2.218:ℝ)^(-0.475:ℝ))^g) := by
      refine o.le.trans ((Real.rpow_le_rpow_of_nonpos (by positivity) l (by norm_num)).trans (le_of_eq ?_))
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
        pow_swap (by norm_num),pow_swap (by norm_num)]
    calc _ ≤ (6/5:ℝ)^f*(4.5/2.218)^g*(((n:ℝ)/512)^(-0.475:ℝ)*(((5/4:ℝ)^(-0.475:ℝ))^f*((2.218:ℝ)^(-0.475:ℝ))^g)) :=
          mul_le_mul_of_nonneg_left o' (by positivity)
      _ = ((n:ℝ)/512)^(-0.475:ℝ)*((6/5*(5/4:ℝ)^(-0.475:ℝ))^f*(4.5/2.218*(2.218:ℝ)^(-0.475:ℝ))^g) := by
        rw [mul_pow,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) alpha_le f)
          (pow_le_pow_left₀ (by positivity) beta_psi g) (by positivity) (by positivity)) (by positivity)
  have p : ((2:ℝ)^(0.4748:ℝ))^K ≤ 2^(0.4748:ℝ)*(n:ℝ)^(1.0001*0.4748:ℝ) := by
    rw [pow_swap (by norm_num)]
    refine (Real.rpow_le_rpow (by positivity) a (by norm_num)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul n0.le]
  have e : ((n:ℝ)/512)^(-0.475:ℝ) = 512^(0.475:ℝ)*(n:ℝ)^(-0.475:ℝ) := by
    rw [Real.div_rpow n0.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 512),div_inv_eq_mul,mul_comm]
  have z : (n:ℝ)^(-0.475:ℝ)*(n:ℝ)^(1.0001*0.4748:ℝ) = (n:ℝ)^(-(0.475-1.0001*0.4748):ℝ) := by
    rw [← Real.rpow_add n0]; congr 1; norm_num
  have r : 1/200 ≤ 25*D*(n:ℝ)^(-(0.475-1.0001*0.4748):ℝ) := by
    refine s.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (by norm_num))
      (by positivity)).trans (le_of_eq ?_))
    rw [e,← z]; ring
  have q' := mul_le_mul_of_nonneg_left q (show 0 ≤ 25*D by positivity)
  have w : 25*D*(1/(10000*D)) = 1/400 := by field_simp; norm_num
  linarith

/-- For infinitely many n, o(n) ≥ n^(−0.475). -/
theorem two_b' : ∃ᶠ n : ℕ in atTop, (n:ℝ)^(-0.475:ℝ) ≤ om n := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨n,⟨m,a,-,b⟩,l⟩ := (two_b.and (eventually_ge_atTop (1024*N))).exists
  refine ⟨m,?_,b⟩
  have : ((1024*N:ℕ):ℝ) ≤ n := by exact_mod_cast l
  push_cast at this
  exact_mod_cast (show (N:ℝ) ≤ m by linarith)
end Kol.Cp
