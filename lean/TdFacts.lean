import TdBase
import HfMain

/-!
# `structure/two-decays`, §2 and (3.2): window errors and the choice of N

`Dw_succ` and `Dw_anti` are Fact 2, `near` is Fact 4, `choice` is the choice of N in (3.2), and
`de_le` is (4.1) with any window size.
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Rm (be be_mul be_abs)
open Kol.Tr (dd dd_seg dd_abs P_dd)

/-! ### Upper limits of bounded functions -/

lemma up {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, u n ≤ C) : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨C,h⟩
lemma down {u : ℕ → ℝ} {c : ℝ} (h : ∀ n, c ≤ u n) : IsCoboundedUnder (· ≤ ·) atTop u :=
  (isBoundedUnder_of ⟨c,h⟩ : IsBoundedUnder (· ≥ ·) atTop u).isCoboundedUnder_le

lemma ls_ev {u : ℕ → ℝ} {C a : ℝ} (h : ∀ n, u n ≤ C) (l : limsup u atTop < a) : ∀ᶠ n in atTop, u n < a :=
  eventually_lt_of_limsup_lt l (up h)

lemma ls_le {u : ℕ → ℝ} {c a : ℝ} (h : ∀ n, c ≤ u n) (l : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ a+ε) :
    limsup u atTop ≤ a :=
  le_of_forall_pos_le_add fun ε hε => limsup_le_of_le (down h) (l ε hε)

lemma le_ls {u : ℕ → ℝ} {C a : ℝ} (h : ∀ n, u n ≤ C) (l : ∃ᶠ n in atTop, a ≤ u n) : a ≤ limsup u atTop :=
  le_limsup_of_frequently_le l (up h)

/-! ### Bounds -/

lemma err_two (k x N : ℕ) : |win k x-bn N| ≤ 2 := by
  have h1 := abs_le.1 (win_abs k x)
  have h2 := abs_le.1 (bn_abs N)
  rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

lemma W_nonneg (k N : ℕ) : 0 ≤ W k N := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

lemma W_two (k N : ℕ) : W k N ≤ 2 := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
  have := sum_le_card_nsmul (range N) (fun x => |win k x-bn N|) 2 fun x _ => err_two k x N
  rw [card_range,nsmul_eq_mul] at this; linarith

lemma W_mul (k N : ℕ) : W k N*N = ∑ x ∈ range N, |win k x-bn N| := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · exact div_mul_cancel₀ _ (Nat.cast_pos.2 h).ne'

lemma Dw_nonneg (k : ℕ) : 0 ≤ Dw k := le_ls (W_two k) (Eventually.of_forall (W_nonneg k)).frequently

lemma Ferr_two (t x N : ℕ) : |F t x-bn N| ≤ 2 := by
  have h1 := abs_le.1 (F_abs t x)
  have h2 := abs_le.1 (bn_abs N)
  rw [abs_le]; constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

lemma w_nonneg (t N x : ℕ) : 0 ≤ w t N x := div_nonneg (L_pos t x).le (Nat.cast_nonneg _)

lemma del_nonneg (t N : ℕ) : 0 ≤ del t N := sum_nonneg fun x _ => mul_nonneg (w_nonneg t N x) (abs_nonneg _)

lemma del_two (t N : ℕ) : del t N ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp [del]
  · have := sum_le_sum fun x (_ : x ∈ range N) => mul_le_mul_of_nonneg_left (Ferr_two t x (P^[t] N)) (w_nonneg t N x)
    rw [← sum_mul,sum_w t h] at this
    rw [del]; linarith

lemma de_nonneg (t : ℕ) : 0 ≤ de t := le_ls (del_two t) (Eventually.of_forall (del_nonneg t)).frequently

lemma it_top (t : ℕ) : Tendsto (P^[t]) atTop atTop := (RO.P_strictMono.iterate t).tendsto_atTop

/-! ### Fact 2 -/

lemma win_succ (k x : ℕ) : win (k+1) x = (win k x+win k (x+2^k))/2 := by
  have h1 := win_mul k x
  have h2 := win_mul k (x+2^k)
  have h3 := win_mul (k+1) x
  have h4 : (0:ℝ) < 2^k := by positivity
  rw [show x+2^(k+1) = x+2^k+2^k by ring,pow_succ] at h3
  have : (win (k+1) x*2-(win k x+win k (x+2^k)))*2^k = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right h4.ne'
  linarith

lemma W_succ (k N : ℕ) : W (k+1) N ≤ W k N+2^k/N := by
  rw [W,W,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : ∀ x ∈ range N, |win (k+1) x-bn N| ≤ |win k x-bn N|/2+|win k (x+2^k)-bn N|/2 := fun x _ => by
    rw [win_succ,show (win k x+win k (x+2^k))/2-bn N = ((win k x-bn N)+(win k (x+2^k)-bn N))/2 by ring,
      abs_div,abs_two]
    linarith [abs_add_le (win k x-bn N) (win k (x+2^k)-bn N)]
  have h2 : ∑ x ∈ range N, |win k (x+2^k)-bn N| ≤ ∑ x ∈ range N, |win k x-bn N|+2*2^k := by
    have e := sum_range_add (fun x => |win k x-bn N|) (2^k) N
    have e' := sum_range_add (fun x => |win k x-bn N|) N (2^k)
    rw [Nat.add_comm] at e
    have h3 := sum_le_card_nsmul (range (2^k)) (fun x => |win k (N+x)-bn N|) 2 fun x _ => err_two k _ N
    rw [card_range,nsmul_eq_mul] at h3
    have h4 := sum_nonneg fun x (_ : x ∈ range (2^k)) => abs_nonneg (win k x-bn N)
    simp only [Nat.add_comm _ (2^k)]
    push_cast at h3
    linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,← sum_div,← sum_div]
  linarith

lemma Dw_succ (k : ℕ) : Dw (k+1) ≤ Dw k := by
  refine ls_le (W_nonneg _) fun ε hε => ?_
  have h1 := ls_ev (W_two k) (show limsup (W k) atTop < Dw k+ε/2 by change Dw k < _; linarith)
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)^k)).eventually_lt_const (half_pos hε)
  filter_upwards [h1,h2] with N a b
  have := W_succ k N
  linarith

/-- Fact 2: D_k does not increase. -/
theorem Dw_anti : Antitone Dw := antitone_nat_of_succ_le Dw_succ

/-! ### Fact 4 -/

lemma near_le (k : ℕ) {M : ℕ} (h : 0 < M) : |bn M-bn (P M)| ≤ W k M+2*W k (P M) := by
  have hM : (0:ℝ) < M := Nat.cast_pos.2 h
  have h1 : ∑ x ∈ range M, |bn M-bn (P M)| ≤ W k M*M+W k (P M)*P M := by
    rw [W_mul,W_mul]
    have : ∑ x ∈ range M, |win k x-bn (P M)| ≤ ∑ x ∈ range (P M), |win k x-bn (P M)| :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_P M)) fun _ _ _ => abs_nonneg _
    refine le_trans ?_ (add_le_add_right this _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := abs_sub_le (bn M) (win k x) (bn (P M))
    rwa [abs_sub_comm (bn M) (win k x)] at this
  rw [sum_const,card_range,nsmul_eq_mul] at h1
  have h2 : (P M:ℝ) ≤ 2*M := by exact_mod_cast Fr.P_two M
  have h3 := mul_le_mul_of_nonneg_left h2 (W_nonneg k (P M))
  refine le_of_mul_le_mul_left (?_ : (M:ℝ)*_ ≤ M*_) hM
  linarith

/-- Fact 4. -/
theorem near (hD : Tendsto Dw atTop (𝓝 0)) : Tendsto (fun M => bn M-bn (P M)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := (hD.eventually_lt_const (show (0:ℝ) < ε/3 by positivity)).exists
  have h1 := ls_ev (W_two k) (show limsup (W k) atTop < ε/3 from hk)
  filter_upwards [h1,(it_top 1).eventually h1,eventually_gt_atTop 0] with M a b c
  rw [Real.dist_eq,sub_zero]
  have := near_le k c
  simp only [Function.iterate_one] at b
  linarith

lemma near_it (hD : Tendsto Dw atTop (𝓝 0)) (i : ℕ) : Tendsto (fun M => bn M-bn (P^[i] M)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih.add ((near hD).comp (it_top i))
    rw [add_zero] at this
    refine this.congr fun M => ?_
    simp only [Function.comp,Function.iterate_succ_apply']; ring

/-! ### The choice of N -/

/-- m* = limsup |β_M|. -/
noncomputable def ms : ℝ := limsup (fun M => |bn M|) atTop

lemma ms_nonneg : 0 ≤ ms := le_ls bn_abs (Eventually.of_forall fun _ => abs_nonneg _).frequently

/-- The first fact: m* ≤ 1/9. -/
theorem ms_ninth : ms ≤ 1/9 := by
  refine ls_le (fun _ => abs_nonneg _) fun ε hε => ?_
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat (80:ℝ)).eventually_lt_const hε
  filter_upwards [h2,eventually_gt_atTop 0] with M b c
  have hM : (0:ℝ) < M := Nat.cast_pos.2 c
  have := dd_ninth (Nat.zero_le M)
  rw [dd_zero,sub_zero,← bn_mul,abs_mul,Nat.abs_cast,Nat.cast_zero,sub_zero] at this
  rw [div_lt_iff₀ hM] at b
  refine le_of_mul_le_mul_right ?_ hM
  linarith

lemma ms_zero (h : ms = 0) : Tr.Mean 0 := by
  have e : (fun x : ℕ => dd x/x) =ᶠ[atTop] bn := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← bn_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.2 hx).ne']
  refine Tendsto.congr' e.symm (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [ls_ev bn_abs (show limsup (fun M => |bn M|) atTop < ε by change ms < ε; rw [h]; exact hε)] with M a
  rwa [Real.dist_eq,sub_zero]

lemma bn_near {a b : ℕ} (h : a ≤ b) (hb : 0 < b) : |bn a-bn b| ≤ 2*((b:ℝ)-a)/b := by
  have hB : (0:ℝ) < b := Nat.cast_pos.2 hb
  have h1 := dd_diff h
  have h2 := bn_mul a
  have h3 := bn_mul b
  have h4 : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.2 (Nat.cast_le.2 h)
  have h5 := mul_le_mul_of_nonneg_right (bn_abs a) h4
  rw [le_div_iff₀ hB]
  calc |bn a-bn b| * b = |(bn a-bn b)*b| := by rw [abs_mul,abs_of_pos hB]
    _ = |bn a*((b:ℝ)-a)-(dd b-dd a)| := by congr 1; linear_combination h2-h3
    _ ≤ |bn a*((b:ℝ)-a)|+|dd b-dd a| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul,abs_of_nonneg h4]; linarith

/-- (3.2): for infinitely many N, the bias is close to m* at all heights i ≤ t, and the mean errors are at
most their upper limits up to ε. -/
theorem choice (hD : Tendsto Dw atTop (𝓝 0)) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in atTop, 180 ≤ N ∧ ∀ i ≤ t, ms-ε ≤ |bn (P^[i] N)| ∧ |bn (P^[i] N)| ≤ ms+ε ∧ del i N ≤ de i+ε := by
  have h1 : ∃ᶠ M in atTop, ms-ε/4 < |bn M| :=
    frequently_lt_of_lt_limsup (down fun _ => abs_nonneg _) (show ms-ε/4 < ms by linarith)
  have h2 : ∃ᶠ N in atTop, ms-ε/2 ≤ |bn (P^[t] N)| := by
    rw [frequently_atTop] at h1 ⊢
    intro n
    obtain ⟨m,hm⟩ := eventually_atTop.1
      ((tendsto_const_div_atTop_nhds_zero_nat (2*2^t:ℝ)).eventually_lt_const (show (0:ℝ) < ε/4 by positivity))
    obtain ⟨M,M1,M2⟩ := h1 (max (P^[t] (n+1)) (max m 1))
    obtain ⟨N,N1,N2⟩ := Hf.tile t M
    have a1 : P^[t] (n+1) ≤ M := (le_max_left _ _).trans M1
    have a2 : m ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans M1)
    have a3 : 0 < M := (le_max_right _ _).trans ((le_max_right _ _).trans M1)
    refine ⟨N,?_,?_⟩
    · have := (RO.P_strictMono.iterate t).lt_iff_lt.1 (a1.trans_lt N2)
      omega
    · have b1 := bn_near N1 a3
      have b2 : (M:ℝ)-P^[t] N ≤ 2^t := by
        have := Hf.gap t N
        have : M ≤ P^[t] N+2^t := by omega
        have : (M:ℝ) ≤ P^[t] N+2^t := by exact_mod_cast this
        linarith
      have b3 := hm M a2
      have b4 : 2*((M:ℝ)-P^[t] N)/M ≤ 2*2^t/M := by gcongr
      have b5 := abs_abs_sub_abs_le (bn (P^[t] N)) (bn M)
      have b6 := (abs_le.1 (b5.trans b1)).1
      linarith
  have h3 : ∀ᶠ N in atTop, ∀ i ∈ range (t+1), |bn N-bn (P^[i] N)| < ε/8 ∧ |bn (P^[i] N)| < ms+ε ∧ del i N < de i+ε := by
    rw [eventually_all_finset]
    intro i _
    have a := (near_it hD i).abs.eventually_lt_const (show |(0:ℝ)| < ε/8 by rw [abs_zero]; positivity)
    have b := (it_top i).eventually (ls_ev bn_abs (show limsup (fun M => |bn M|) atTop < ms+ε by change ms < _; linarith))
    have c := ls_ev (del_two i) (show limsup (del i) atTop < de i+ε by change de i < _; linarith)
    filter_upwards [a,b,c] with N x y z using ⟨x,y,z⟩
  refine (h2.and_eventually (h3.and (eventually_ge_atTop 180))).mono ?_
  rintro N ⟨a,b,c⟩
  refine ⟨c,fun i hi => ?_⟩
  obtain ⟨x,y,z⟩ := b i (mem_range.2 (by omega))
  obtain ⟨x',-,-⟩ := b t (mem_range.2 (by omega))
  refine ⟨?_,y.le,z.le⟩
  have e1 := (abs_le.1 (abs_abs_sub_abs_le (bn N) (bn (P^[t] N)))).1
  have e2 := (abs_le.1 (abs_abs_sub_abs_le (bn N) (bn (P^[i] N)))).2
  linarith

/-! ### (4.1) -/

/-- (4.1), with windows of any size. -/
theorem de_le (t k : ℕ) : de t ≤ Dw k+2^k*(9/13)^t := by
  refine ls_le (del_nonneg t) fun ε hε => ?_
  have h1 := (it_top t).eventually (ls_ev (W_two k) (show limsup (W k) atTop < Dw k+ε/2 by change Dw k < _; linarith))
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat (90*2^k:ℝ)).eventually_lt_const (half_pos hε)
  filter_upwards [h1,h2,eventually_ge_atTop 180] with N a b c
  have hN : (0:ℝ) < N := Nat.cast_pos.2 (by omega)
  have h0 := it_pos t (show 0 < N by omega)
  have h3 := del_le t k (show 0 < N by omega)
  have h4 := it_down t (Nat.zero_le N)
  rw [it_zero] at h4
  push_cast at h4
  have h5 : (0:ℝ) < (13/9)^t := by positivity
  have h5' : (1:ℝ) ≤ (13/9)^t := one_le_pow₀ (by norm_num)
  have e : (9/13:ℝ)^t*(13/9)^t = 1 := by rw [← mul_pow]; norm_num
  have h6 : (0:ℝ) < (9/13)^t := by positivity
  have h6' : (9/13:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h7 : (N:ℝ)/P^[t] N ≤ (9/13)^t+90/N := by
    have g1 : (N:ℝ) ≤ (9/13)^t*P^[t] N+90 := by
      have := mul_le_mul_of_nonneg_left h4 h6.le
      have g3 : (9/13:ℝ)^t*((13/9)^t*((N:ℝ)-0-90)+90) = (N-90)+90*(9/13)^t := by linear_combination ((N:ℝ)-90)*e
      linarith
    have g2 : (N:ℝ) ≤ P^[t] N := by exact_mod_cast le_P_iter t N
    rw [div_le_iff₀ h0]
    have : (90:ℝ) ≤ 90/N*P^[t] N := by rw [div_mul_eq_mul_div,le_div_iff₀ hN]; linarith
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 2^k by positivity)
  have e1 : (2:ℝ)^k*((9/13)^t+90/N) = 2^k*(9/13)^t+90*2^k/N := by ring
  have e2 : (2:ℝ)^k*((N:ℝ)/P^[t] N) = 2^k*N/P^[t] N := by ring
  linarith

end Kol.Td
