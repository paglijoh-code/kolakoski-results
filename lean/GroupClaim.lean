import GroupCover
import ScaleFirst

/-! # Ordered groups of copies with common split heights: the asymptotic theorem
(results/returns/ordered-groups) -/
namespace Kol.Groups
open Function Finset Filter _root_.Real

variable {ε : ℝ} {n N x : ℕ}

lemma lt_u {R : ℕ} (h : (N:ℝ) ≤ (5/4)^R) : N < Kol.u (R+6) := by
  have a := Kol.Pairs.u_ge 6
  have b := Kol.Scale.five_four (show 8 ≤ Kol.u 6 by omega) R
  have e : P^[R] (Kol.u 6) = Kol.u (R+6) := (iterate_add_apply P R 6 2).symm
  rw [e] at b
  have c : (8:ℝ) ≤ Kol.u 6 := by exact_mod_cast (show 8 ≤ Kol.u 6 by omega)
  have p : (0:ℝ) < (5/4)^R := by positivity
  have : (N:ℝ) < Kol.u (R+6) := by nlinarith
  exact_mod_cast this

lemma pow_ceil {s : ℝ} (s0 : 0 < s) : s ≤ (5/4)^⌈log s/log (5/4)⌉₊ := by
  have l : 0 < log (5/4) := log_pos (by norm_num)
  have h := Nat.le_ceil (log s/log (5/4))
  rw [div_le_iff₀ l,← log_pow] at h
  exact (log_le_log_iff s0 (by positivity)).mp h

/-- The exponent γ of the note. -/
noncomputable def gam (ε : ℝ) : ℝ := min (ε/20) (1/4)

set_option maxHeartbeats 2000000 in
/-- **Claim**, from at least ⌊n^ε⌋/2 disjoint last occurrences of length n ending by N. -/
theorem ordered_groups (ε0 : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ,
    (∀ x ∈ B, x+n ≤ ⌊(n:ℝ)^(1+ε)⌋₊ ∧ NoLater n x) → (∀ x ∈ B, ∀ y ∈ B, x < y → x+n ≤ y) →
    (⌊(n:ℝ)^ε⌋₊:ℝ)/2 ≤ #B →
    ∃ L d j : ℕ, c*log n ≤ d ∧ (j:ℝ) ≤ K*log n ∧ L ≤ ⌊(n:ℝ)^gam ε⌋₊ ∧ ⌊(n:ℝ)^gam ε⌋₊ < 2*L ∧
      Ordered ⌊(n:ℝ)^(1+ε)⌋₊ L d j := by
  obtain ⟨C,C0,hC⟩ := word_count
  have l54 : 0 < log (5/4) := log_pos (by norm_num)
  set γ := gam ε with hγ
  have γ0 : 0 < γ := lt_min (by linarith) (by norm_num)
  have γ1 : γ ≤ ε/20 := min_le_left _ _
  have γ2 : γ ≤ 1/4 := min_le_right _ _
  set K := 2/log (5/4) with hK
  have K0 : 0 < K := by positivity
  -- the weight z
  obtain ⟨z,z0,z1,zK⟩ : ∃ z : ℝ, 0 < z ∧ z < 1 ∧ K*log (1+z) ≤ ε/8 := by
    refine ⟨min (1/2) (ε/(8*K)),lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num),?_⟩
    set z := min (1/2) (ε/(8*K))
    have z0 : 0 < z := lt_min (by norm_num) (by positivity)
    have a := log_le_sub_one_of_pos (show 0 < 1+z by linarith)
    have b : z ≤ ε/(8*K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at b
    have := mul_le_mul_of_nonneg_left a K0.le
    linarith
  have lz : 0 < -log z := by have := log_neg z0 z1; linarith
  set c := ε/(32*(-log z)) with hc
  have c0 : 0 < c := by positivity
  have cz : c*(32*(-log z)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,c0,K,?_⟩
  have ltop : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have E1 := ((tendsto_exp_atTop.comp (ltop.atTop_mul_const γ0))).eventually_ge_atTop 51
  have E2 := ((tendsto_exp_atTop.comp (ltop.atTop_mul_const (show (0:ℝ) < 3/4 by norm_num))))
    |>.eventually_gt_atTop 128
  have E3 := ltop.eventually_ge_atTop (2*log (5/4))
  set Q := (4*(z⁻¹)^4+1)*(16*C*((2+ε)*K+9)^2) with hQ
  -- powers beat logarithms
  have E4 : ∀ᶠ n : ℕ in atTop, Q*(log n+1)^2 ≤ exp (log n*(ε/8)) := by
    have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
    have lim2 := lim.comp (tendsto_atTop_add_const_right _ (1:ℝ)
      (ltop.atTop_mul_const (show 0 < ε/8 by linarith)))
    have ev := lim2.eventually (gt_mem_nhds (show 0 <
      ((|Q|+1)*exp 1*(8/ε+1)^2)⁻¹ by positivity))
    filter_upwards [ev,ltop.eventually_ge_atTop 0] with n h l0
    simp only [comp_apply] at h
    set y := log n*(ε/8)+1 with hy
    have y0 : 0 < y := by positivity
    have e8 : log n+1 ≤ (8/ε+1)*y := by
      have : 8/ε*(log n*(ε/8)) = log n := by field_simp
      have : 0 ≤ log n*(ε/8) := by positivity
      have : 0 < 8/ε := by positivity
      rw [hy]; nlinarith
    rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),inv_mul_eq_div,lt_div_iff₀ (by positivity)] at h
    have p := pow_le_pow_left₀ (by positivity) e8 2
    have q : exp y = exp (log n*(ε/8))*exp 1 := by rw [hy,exp_add]
    rw [q] at h
    have q1 : Q ≤ |Q|+1 := (le_abs_self Q).trans (by linarith)
    have r1 : Q*(log n+1)^2 ≤ (|Q|+1)*((8/ε+1)*y)^2 :=
      (mul_le_mul_of_nonneg_right q1 (by positivity)).trans
        (mul_le_mul_of_nonneg_left p (by positivity))
    have r2 : (|Q|+1)*((8/ε+1)*y)^2*exp 1 < exp (log n*(ε/8))*exp 1 := by
      calc _ = y^2*((|Q|+1)*exp 1*(8/ε+1)^2) := by ring
        _ < _ := h
    exact r1.trans (lt_of_mul_lt_mul_right r2 (exp_pos 1).le).le
  filter_upwards [E1,E2,E3,E4,eventually_gt_atTop 0,ltop.eventually_ge_atTop 1]
    with n e1 e2 e3 e4 n0 l1 B hB disj cB
  simp only [comp_apply] at e1 e2
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  set l := log n with hl
  have pw (s : ℝ) : (n:ℝ)^s = exp (l*s) := rpow_def_of_pos nr s
  set H := ⌊(n:ℝ)^γ⌋₊ with hH
  set N := ⌊(n:ℝ)^(1+ε)⌋₊ with hN
  have Hle : (H:ℝ) ≤ exp (l*γ) := by rw [← pw]; exact Nat.floor_le (by positivity)
  have H50 : 50 ≤ H := Nat.le_floor (by rw [pw]; push_cast; linarith)
  have Hn : 128*H < n := by
    have : exp (l*γ) ≤ exp (l*(1/4)) := exp_le_exp.mpr (by nlinarith)
    have e : (n:ℝ) = exp (l*(3/4))*exp (l*(1/4)) := by
      rw [← exp_add,show l*(3/4)+l*(1/4) = l by ring,hl,exp_log nr]
    have := exp_pos (l*(1/4))
    have : (128*H:ℝ) < n := by rw [e]; nlinarith
    exact_mod_cast this
  set J := ⌈log n/log (5/4)⌉₊+1 with hJ
  have J1 : 4^J*n < 5^J := by
    have a := pow_ceil nr
    rw [div_pow,le_div_iff₀ (by positivity)] at a
    have a : n*4^⌈log n/log (5/4)⌉₊ ≤ 5^⌈log n/log (5/4)⌉₊ := by exact_mod_cast a
    rw [hJ,pow_succ,pow_succ]
    have : 0 < 5^⌈log n/log (5/4)⌉₊ := by positivity
    nlinarith
  have J2 : (J:ℝ) ≤ K*l := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ log n/log (5/4) by positivity)
    rw [hJ,hK]; push_cast
    have : 2 ≤ l/log (5/4) := (le_div_iff₀ l54).mpr e3
    have : 2/log (5/4)*l = l/log (5/4)+l/log (5/4) := by ring
    linarith
  have N0 : (0:ℝ) < (n:ℝ)^(1+ε) := by positivity
  set R := ⌈log ((n:ℝ)^(1+ε))/log (5/4)⌉₊+6 with hR
  have R1 : N < Kol.u R := lt_u ((Nat.floor_le N0.le).trans (pow_ceil N0))
  have R2 : (R:ℝ) ≤ (1+ε)*K*l+7 := by
    have e : log ((n:ℝ)^(1+ε)) = l*(1+ε) := by rw [pw,log_exp]
    have a := Nat.ceil_lt_add_one (show 0 ≤ log ((n:ℝ)^(1+ε))/log (5/4) by rw [e]; positivity)
    rw [hR]; push_cast
    have : log ((n:ℝ)^(1+ε))/log (5/4) ≤ (1+ε)*K*l := by
      rw [e,hK]
      have : l*(1+ε)/log (5/4)*2 = (1+ε)*(2/log (5/4))*l := by ring
      have : 0 ≤ l*(1+ε)/log (5/4) := by positivity
      linarith
    linarith
  set m := ⌈exp (l*(ε/2))*(z⁻¹)^4⌉₊+1 with hm
  have zi : 1 < z⁻¹ := (one_lt_inv₀ z0).mpr z1
  have m2 : (m:ℝ) ≤ 4*(z⁻¹)^4*exp (l*(ε/2)) := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ exp (l*(ε/2))*(z⁻¹)^4 by positivity)
    rw [hm]; push_cast
    have : 1 ≤ exp (l*(ε/2)) := one_le_exp (by positivity)
    have : 1 ≤ (z⁻¹)^4 := one_le_pow₀ zi.le
    have : 1 ≤ exp (l*(ε/2))*(z⁻¹)^4 := one_le_mul_of_one_le_of_one_le ‹_› ‹_›
    linarith
  have big : (J+1)*(H*(C*H^5))*(R+1)*(2*m) < #B := by
    have b1 : exp (l*ε)-1 < ⌊(n:ℝ)^ε⌋₊ := by
      have := Nat.lt_floor_add_one ((n:ℝ)^ε)
      rw [pw] at this ⊢; linarith
    have Cr : (0:ℝ) < C := by exact_mod_cast C0
    have h6 : (H:ℝ)*(C*(H:ℝ)^5) ≤ C*exp (l*(3*ε/10)) := by
      have a := pow_le_pow_left₀ (Nat.cast_nonneg H) Hle 6
      rw [← exp_nat_mul] at a
      have b : exp (((6:ℕ):ℝ)*(l*γ)) ≤ exp (l*(3*ε/10)) := exp_le_exp.mpr (by push_cast; nlinarith)
      calc _ = C*(H:ℝ)^6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (a.trans b) Cr.le
    set M := (2+ε)*K+9 with hM
    have M0 : 0 < M := by positivity
    have j1 : (J:ℝ)+1 ≤ M*(l+1) := by rw [hM]; nlinarith [mul_pos K0 ε0,mul_pos (mul_pos K0 ε0) (show 0 < l by linarith)]
    have r1 : (R:ℝ)+1 ≤ M*(l+1) := by rw [hM]; nlinarith [mul_pos K0 ε0,mul_pos (mul_pos K0 ε0) (show 0 < l by linarith)]
    have tot : ((J:ℝ)+1)*(H*(C*(H:ℝ)^5))*(R+1)*(2*m) ≤
        (M*(l+1))*(C*exp (l*(3*ε/10)))*(M*(l+1))*(2*(4*(z⁻¹)^4*exp (l*(ε/2)))) := by
      gcongr
    have x4 : Q*(l+1)^2*exp (l*(3*ε/10))*exp (l*(ε/2)) ≤ exp (l*(ε/8))*exp (l*(3*ε/10))*exp (l*(ε/2)) := by
      gcongr
    have x5 : exp (l*(ε/8))*exp (l*(3*ε/10))*exp (l*(ε/2)) ≤ exp (l*ε) := by
      rw [← exp_add,← exp_add]; exact exp_le_exp.mpr (by nlinarith)
    have x6 : 16*C*M^2*(l+1)^2*exp (l*(3*ε/10))*exp (l*(ε/2)) ≥ 16 := by
      have a1 : (1:ℝ) ≤ C := by exact_mod_cast C0
      have a2 : 1 ≤ M^2 := one_le_pow₀ (by rw [hM]; have := mul_pos (show 0 < 2+ε by linarith) K0; linarith)
      have a3 : 1 ≤ (l+1)^2 := one_le_pow₀ (by linarith)
      have a4 : 1 ≤ exp (l*(3*ε/10)) := one_le_exp (by positivity)
      have a5 : 1 ≤ exp (l*(ε/2)) := one_le_exp (by positivity)
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3) a4) a5
      linarith
    have x7 : Q*(l+1)^2*exp (l*(3*ε/10))*exp (l*(ε/2)) =
        8*((M*(l+1))*(C*exp (l*(3*ε/10)))*(M*(l+1))*(2*(4*(z⁻¹)^4*exp (l*(ε/2)))))
        +16*C*M^2*(l+1)^2*exp (l*(3*ε/10))*exp (l*(ε/2)) := by rw [hQ]; ring
    have t0 : 0 ≤ (M*(l+1))*(C*exp (l*(3*ε/10)))*(M*(l+1))*(2*(4*(z⁻¹)^4*exp (l*(ε/2)))) := by
      positivity
    have : (((J+1)*(H*(C*H^5))*(R+1)*(2*m):ℕ):ℝ) < #B := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨j,L,i,W,S,jJ,L1,L2,hi,mS,g1,g2⟩ := classes hC H50 Hn hB disj R1 J1 (Nat.le_add_left 1 _) big
  have jl : (j:ℝ) ≤ K*l := (show (j:ℝ) ≤ J by exact_mod_cast jJ).trans J2
  refine ⟨L,⌈c*l⌉₊,j,Nat.le_ceil _,jl,L1,L2,core z0 z1.le hi g1 g2 ?_⟩
  -- enough occurrences for 4d heights
  have a1 : (1+z)^j ≤ exp (l*(ε/8)) := by
    rw [show (1+z)^j = exp (j*log (1+z)) by rw [exp_nat_mul,exp_log (by linarith)]]
    apply exp_le_exp.mpr
    have b1 := mul_le_mul_of_nonneg_right jl (log_nonneg (show 1 ≤ 1+z by linarith))
    have b2 := mul_le_mul_of_nonneg_right zK (show 0 ≤ l by linarith)
    linarith
  have a2 : exp (-(l*(ε/8)))*z^4 ≤ z^(4*⌈c*l⌉₊) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ c*l by positivity)
    have e (q : ℕ) : z^q = exp (q*log z) := by rw [exp_nat_mul,exp_log z0]
    rw [e,e,← exp_add]
    apply exp_le_exp.mpr
    push_cast
    have := mul_le_mul_of_nonneg_right h.le lz.le
    have : c*l*(-log z) = l*(ε/32) := by rw [← cz]; ring
    linarith
  have a3 : exp (l*(ε/2))*(z⁻¹)^4 < #S := by
    have : exp (l*(ε/2))*(z⁻¹)^4 < m := by
      rw [hm]; push_cast
      linarith [Nat.le_ceil (exp (l*(ε/2))*(z⁻¹)^4)]
    exact this.trans_le (by exact_mod_cast mS)
  calc (1+z)^j ≤ exp (l*(ε/8)) := a1
    _ ≤ exp (l*(3*ε/8)) := exp_le_exp.mpr (by nlinarith)
    _ = exp (l*(ε/2))*(z⁻¹)^4*(exp (-(l*(ε/8)))*z^4) := by
      rw [show l*(3*ε/8) = l*(ε/2)+-(l*(ε/8)) by ring,exp_add]
      have : (z⁻¹)^4*z^4 = 1 := by rw [← mul_pow,inv_mul_cancel₀ z0.ne',one_pow]
      linear_combination (-(exp (l*(ε/2))*exp (-(l*(ε/8)))))*this
    _ < #S*(exp (-(l*(ε/8)))*z^4) := mul_lt_mul_of_pos_right a3 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)

/-- Successive disjoint words give the supply. -/
lemma blocks (n0 : 0 < n) (h : ∀ x < ⌊(n:ℝ)^(1+ε)⌋₊, NoLater n x) :
    ∃ B : Finset ℕ, (∀ x ∈ B, x+n ≤ ⌊(n:ℝ)^(1+ε)⌋₊ ∧ NoLater n x) ∧
      (∀ x ∈ B, ∀ y ∈ B, x < y → x+n ≤ y) ∧ (⌊(n:ℝ)^ε⌋₊:ℝ)/2 ≤ #B := by
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have fit : ⌊(n:ℝ)^ε⌋₊*n ≤ ⌊(n:ℝ)^(1+ε)⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [rpow_add nr,rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) nr.le
  have inj : Injective fun i => i*n := fun a b e => Nat.eq_of_mul_eq_mul_right n0 e
  refine ⟨(range ⌊(n:ℝ)^ε⌋₊).image fun i => i*n,fun x hx => ?_,fun x hx y hy l => ?_,?_⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (Nat.mul_le_mul_right n (Nat.succ_le_of_lt (mem_range.mp hi))).trans fit
    rw [Nat.succ_mul] at this
    exact ⟨this,h _ (by omega)⟩
  · obtain ⟨i,-,rfl⟩ := mem_image.mp hx
    obtain ⟨i',-,rfl⟩ := mem_image.mp hy
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right l))
    rwa [Nat.succ_mul] at this
  · rw [card_image_of_injective _ inj,card_range]
    have : (0:ℝ) ≤ ⌊(n:ℝ)^ε⌋₊ := Nat.cast_nonneg _
    linarith

/-- **Claim**, when no n-word starting before N = ⌊n^(1+ε)⌋ has a later copy. -/
theorem claim (ε0 : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
    (∀ x < ⌊(n:ℝ)^(1+ε)⌋₊, NoLater n x) →
    ∃ L d j : ℕ, c*log n ≤ d ∧ (j:ℝ) ≤ K*log n ∧ L ≤ ⌊(n:ℝ)^gam ε⌋₊ ∧ ⌊(n:ℝ)^gam ε⌋₊ < 2*L ∧
      Ordered ⌊(n:ℝ)^(1+ε)⌋₊ L d j := by
  obtain ⟨c,c0,K,H⟩ := ordered_groups ε0
  refine ⟨c,c0,K,?_⟩
  filter_upwards [H,eventually_gt_atTop 0] with n h n0 g
  obtain ⟨B,b1,b2,b3⟩ := blocks n0 g
  exact h B b1 b2 b3

/-- The hypothesis holds when the first cut with a later n-copy is at least N. -/
theorem of_first (h : ⌊(n:ℝ)^(1+ε)⌋₊ ≤ Kol.Scale.X1 n) : ∀ x < ⌊(n:ℝ)^(1+ε)⌋₊, NoLater n x :=
  fun x hx y l e => absurd (Nat.sInf_le (show x ∈ {x | ∃ y > x, seg y (y+n) = seg x (x+n)} from
    ⟨y,l,e⟩)) (not_le.mpr (hx.trans_le h))

/-- If for every ε > 0 there are no such configurations at large n, the first cut with a later
n-copy is at most n^(1+o(1)). -/
theorem first_small (h : ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, ¬ ∃ L d j : ℕ,
      c*log n ≤ d ∧ (j:ℝ) ≤ K*log n ∧ L ≤ ⌊(n:ℝ)^gam ε⌋₊ ∧ ⌊(n:ℝ)^gam ε⌋₊ < 2*L ∧
      Ordered ⌊(n:ℝ)^(1+ε)⌋₊ L d j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (Kol.Scale.X1 n:ℝ) ≤ (n:ℝ)^(1+ε) := by
  intro ε ε0
  obtain ⟨c,c0,K,H⟩ := claim ε0
  filter_upwards [H,h ε ε0 c c0 K] with n a b
  by_contra! w
  exact b (a (of_first (Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans w.le))))

#print axioms ordered_groups
#print axioms claim
#print axioms first_small
end Kol.Groups
