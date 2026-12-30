import TdOne

/-!
# `structure/two-decays`, Theorem 5: large window errors on one side

The sign σ = 1 stands for errors below the bias of the beginning (condition (T)), σ = -1 for errors above it.
`moment` turns the tail condition into an exponential moment, `tiles_moment` moves it to the tiles, and
`side_low`, `side_high` are the two entropy estimates.
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Tr (dd)

/-- The part of the window error on the side σ. -/
noncomputable def X (σ : ℝ) (k N x : ℕ) : ℝ := max (σ*(bn N-win k x)) 0
/-- The part of the tile error on the side σ. -/
noncomputable def Y (σ : ℝ) (i N x : ℕ) : ℝ := max (σ*(bn (P^[i] N)-F i x)) 0
open Classical in
/-- The share of the cuts below N with a window error at least ε on the side σ. -/
noncomputable def fr (σ ε : ℝ) (k N : ℕ) : ℝ := (((range N).filter fun x => ε ≤ σ*(bn N-win k x)).card:ℝ)/N
/-- Condition (T), on the side σ. -/
def Tail (σ a : ℝ) : Prop := ∀ ε > 0, ∀ η > 0, ∀ᶠ k : ℕ in atTop, limsup (fr σ ε k) atTop ≤ Real.exp ((-a*ε+η)*k)

variable {σ a c : ℝ} {k s t i N : ℕ}

lemma Tail.mono {a' : ℝ} (h : Tail σ a) (l : a' ≤ a) : Tail σ a' := fun ε hε η hη => by
  filter_upwards [h ε hε η hη] with k hk
  refine hk.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  have := mul_le_mul_of_nonneg_right l hε.le
  linarith

lemma sg_abs (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : |σ*x| = |x| := by
  rcases hσ with rfl | rfl <;> simp

lemma X_two (hσ : σ = 1 ∨ σ = -1) (k N x : ℕ) : X σ k N x ≤ 2 := by
  refine max_le ((le_abs_self _).trans ?_) (by norm_num)
  rw [sg_abs hσ,abs_sub_comm]; exact err_two k x N

lemma Y_two (hσ : σ = 1 ∨ σ = -1) (i N x : ℕ) : Y σ i N x ≤ 2 := by
  refine max_le ((le_abs_self _).trans ?_) (by norm_num)
  rw [sg_abs hσ,abs_sub_comm]; exact Ferr_two i x _

lemma Y_nonneg (σ : ℝ) (i N x : ℕ) : 0 ≤ Y σ i N x := le_max_right _ _

/-! ### Jensen -/

lemma jens {S : Finset ℕ} {p g : ℕ → ℝ} (hp : ∀ x ∈ S, 0 ≤ p x) (h1 : ∑ x ∈ S, p x = 1)
    (h : ∑ x ∈ S, p x*Real.exp (g x) ≤ Real.exp c) : ∑ x ∈ S, p x*g x ≤ c := by
  have h2 : ∑ x ∈ S, p x*(Real.exp c*(1+g x-c)) ≤ Real.exp c := by
    refine le_trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp x hx)) h
    have := Real.add_one_le_exp (g x-c)
    calc Real.exp c*(1+g x-c) ≤ Real.exp c*Real.exp (g x-c) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h3 : ∑ x ∈ S, p x*(Real.exp c*(1+g x-c)) = Real.exp c*(∑ x ∈ S, p x*g x+(1-c)*∑ x ∈ S, p x) := by
    rw [mul_sum S p (1-c),← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h3,h1] at h2
  have := le_of_mul_le_mul_left (h2.trans_eq (mul_one _).symm) (Real.exp_pos c)
  linarith

lemma jens' {S : Finset ℕ} {p g : ℕ → ℝ} (hp : ∀ x ∈ S, 0 ≤ p x) (h1 : ∑ x ∈ S, p x = 1) :
    Real.exp (∑ x ∈ S, p x*g x) ≤ ∑ x ∈ S, p x*Real.exp (g x) := by
  have h0 : 0 < ∑ x ∈ S, p x*Real.exp (g x) := by
    refine (sum_nonneg fun x hx => mul_nonneg (hp x hx) (Real.exp_pos _).le).lt_of_ne' fun e => ?_
    have := (sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hp x hx) (Real.exp_pos _).le).1 e
    have : ∑ x ∈ S, p x = 0 := sum_eq_zero fun x hx => (mul_eq_zero.1 (this x hx)).resolve_right (Real.exp_pos _).ne'
    linarith
  rw [← Real.le_log_iff_exp_le h0]
  exact jens hp h1 (by rw [Real.exp_log h0])

/-! ### The exponential moment -/

/-- (T) bounds the mean of e^{akX_k} by e^{o(k)}. -/
theorem moment (hσ : σ = 1 ∨ σ = -1) (a0 : 0 < a) (hT : Tail σ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, (∑ x ∈ range N, Real.exp (a*k*X σ k N x))/N ≤ Real.exp (η*k) := by
  classical
  set δ := η/(4*a) with eδ
  have δ0 : 0 < δ := by positivity
  have aδ : a*δ = η/4 := by rw [eδ]; field_simp
  set J := ⌊2/δ⌋₊+1
  have h1 : ∀ᶠ k : ℕ in atTop, ∀ j ∈ range J,
      limsup (fr σ (((j:ℝ)+1)*δ) k) atTop ≤ Real.exp ((-a*(((j:ℝ)+1)*δ)+η/4)*k) := by
    rw [eventually_all_finset]
    exact fun j _ => hT _ (by positivity) _ (by positivity)
  have h2 : ∀ᶠ k : ℕ in atTop, (1+(J:ℝ)) ≤ Real.exp (η/4*k) := by
    have : Tendsto (fun k : ℕ => Real.exp (η/4*k)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    exact this.eventually_ge_atTop _
  filter_upwards [h1,h2,eventually_gt_atTop 0] with k a1 a2 k0
  have k0' : (0:ℝ) < k := Nat.cast_pos.2 k0
  have h3 : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range J, fr σ (((j:ℝ)+1)*δ) k N < Real.exp ((-a*(((j:ℝ)+1)*δ)+η/2)*k) := by
    rw [eventually_all_finset]
    intro j hj
    refine ls_ev (C := 1) (fun N => ?_) ((a1 j hj).trans_lt (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) k0')))
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast (card_filter_le _ _).trans (card_range N).le
  filter_upwards [h3,eventually_gt_atTop 0] with N b1 N0
  have hN : (0:ℝ) < N := Nat.cast_pos.2 N0
  have ak : 0 < a*k := by positivity
  have key : ∀ x ∈ range N, Real.exp (a*k*X σ k N x) ≤ Real.exp (a*k*δ)*(1+∑ j ∈ range J,
      Real.exp (a*k*(((j:ℝ)+1)*δ))*(if ((j:ℝ)+1)*δ ≤ σ*(bn N-win k x) then 1 else 0)) := by
    intro x _
    have hX := X_two hσ k N x
    have pos : ∀ j ∈ range J, 0 ≤ Real.exp (a*k*(((j:ℝ)+1)*δ))*(if ((j:ℝ)+1)*δ ≤ σ*(bn N-win k x) then (1:ℝ) else 0) :=
      fun j _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
    rcases lt_or_ge (X σ k N x) δ with h | h
    · have : Real.exp (a*k*X σ k N x) ≤ Real.exp (a*k*δ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le ak.le)
      have := mul_nonneg (Real.exp_pos (a*k*δ)).le (sum_nonneg pos)
      rw [mul_add,mul_one]; linarith
    · have x1 : 1 ≤ ⌊X σ k N x/δ⌋₊ := Nat.one_le_floor_iff _ |>.2 ((one_le_div δ0).2 h)
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le x1
      have x2 := Nat.floor_le (show 0 ≤ X σ k N x/δ from div_nonneg (δ0.le.trans h) δ0.le)
      have x3 := Nat.lt_floor_add_one (X σ k N x/δ)
      rw [hj] at x2 x3
      rw [le_div_iff₀ δ0] at x2
      rw [div_lt_iff₀ δ0] at x3
      push_cast at x2 x3
      have x4 : j ∈ range J := by
        have : ⌊X σ k N x/δ⌋₊ ≤ ⌊2/δ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hX δ0.le)
        exact mem_range.2 (by omega)
      have x5 : X σ k N x = σ*(bn N-win k x) := by
        rcases max_cases (σ*(bn N-win k x)) 0 with ⟨e,-⟩ | ⟨e,-⟩
        · exact e
        · have : X σ k N x = 0 := e
          linarith
      have x6 := single_le_sum pos x4
      rw [ite_eq_left (by rw [← x5]; linarith),mul_one] at x6
      calc Real.exp (a*k*X σ k N x) ≤ Real.exp (a*k*δ)*Real.exp (a*k*(((j:ℝ)+1)*δ)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) ak.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  rw [div_le_iff₀ hN]
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_comm,sum_const,card_range,nsmul_eq_mul,mul_one]
  have h4 : ∑ j ∈ range J, ∑ x ∈ range N, Real.exp (a*k*(((j:ℝ)+1)*δ))*(if ((j:ℝ)+1)*δ ≤ σ*(bn N-win k x) then (1:ℝ) else 0) ≤
      J*(Real.exp (η/2*k)*N) := by
    have := sum_le_card_nsmul (range J) (fun j => ∑ x ∈ range N, Real.exp (a*k*(((j:ℝ)+1)*δ))*
      (if ((j:ℝ)+1)*δ ≤ σ*(bn N-win k x) then (1:ℝ) else 0)) (Real.exp (η/2*k)*N) fun j hj => by
      rw [← mul_sum,sum_boole]
      have := (b1 j hj).le
      rw [fr,div_le_iff₀ hN] at this
      refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← mul_assoc,← Real.exp_add]; congr 2; ring
    rwa [card_range,nsmul_eq_mul] at this
  have h5 : (1:ℝ) ≤ Real.exp (η/2*k) := Real.one_le_exp (by positivity)
  have e1 : a*k*δ = η/4*k := by linear_combination (k:ℝ)*aδ
  calc _ ≤ Real.exp (a*k*δ)*(N+J*(Real.exp (η/2*k)*N)) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (a*k*δ)*((1+J)*(Real.exp (η/2*k)*N)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      nlinarith
    _ ≤ Real.exp (a*k*δ)*(Real.exp (η/4*k)*(Real.exp (η/2*k)*N)) := by gcongr
    _ = Real.exp (η*k)*N := by
      rw [e1,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; ring

lemma abs_side (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : |x| = 2*max (σ*x) 0-σ*x := by
  rcases hσ with rfl | rfl
  · rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h,max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos h,max_eq_right (by linarith)]; ring
  · rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h,max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h,max_eq_left (by linarith)]; ring

/-- The signed errors have mean O(2^k/N), so one side bounds the mean error. -/
lemma W_side (hσ : σ = 1 ∨ σ = -1) (k : ℕ) : W k N ≤ 2*((∑ x ∈ range N, X σ k N x)/N)+2^k/N := by
  have h1 := win_sum k (Nat.zero_le N)
  rw [dd_zero,sub_zero,← range_eq_Ico,← bn_mul] at h1
  have h2 : ∑ x ∈ range N, |win k x-bn N| = 2*∑ x ∈ range N, X σ k N x+σ*(∑ x ∈ range N, win k x-bn N*N) := by
    have e : bn N*N = ∑ _x ∈ range N, bn N := by rw [sum_const,card_range,nsmul_eq_mul]; ring
    rw [e,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [abs_sub_comm,abs_side hσ (bn N-win k x),X]; ring
  have h3 := (le_abs_self _).trans_eq (sg_abs hσ (∑ x ∈ range N, win k x-bn N*N))
  rw [W,h2,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- (T) implies D_k → 0. -/
theorem Tail.decay (hσ : σ = 1 ∨ σ = -1) (a0 : 0 < a) (hT : Tail σ a) : Tendsto Dw atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,h1,k0⟩ := ((moment hσ a0 hT (show 0 < a*ε/4 by positivity)).and (eventually_gt_atTop 0)).exists
  have k0' : (0:ℝ) < k := Nat.cast_pos.2 k0
  have h2 := (tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)^k)).eventually_lt_const (show (0:ℝ) < ε/4 by positivity)
  have h3 : Dw k ≤ 3*ε/4 := by
    refine limsup_le_of_le (down (W_nonneg k)) ?_
    filter_upwards [h1,h2,eventually_gt_atTop 0] with N b1 b2 N0
    have hN : (0:ℝ) < N := Nat.cast_pos.2 N0
    have h4 := jens (S := range N) (p := fun _ => 1/(N:ℝ)) (g := fun x => a*k*X σ k N x) (c := a*ε/4*k)
      (fun _ _ => by positivity) (by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div_cancel hN.ne'])
      (by rw [← mul_sum,one_div,inv_mul_eq_div]; exact b1)
    have h5 : ∑ x ∈ range N, 1/(N:ℝ)*(a*k*X σ k N x) = a*k*((∑ x ∈ range N, X σ k N x)/N) := by
      rw [sum_div,mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [h5] at h4
    have h6 : (∑ x ∈ range N, X σ k N x)/N ≤ ε/4 :=
      le_of_mul_le_mul_left (h4.trans_eq (by ring)) (show 0 < a*k by positivity)
    have := W_side (N := N) hσ k
    linarith
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Dw_nonneg n)]
  have := Dw_anti hn
  linarith

/-! ### From windows to tiles -/

lemma Y_tile (hσ : σ = 1 ∨ σ = -1) (k i N x : ℕ) :
    Y σ i N x*L i x ≤ ∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y+2^k := by
  have h1 := win_sum k (it_lt i x).le
  have h0 : 0 ≤ ∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y := sum_nonneg fun _ _ => le_max_right _ _
  have h2 : ∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), σ*(bn (P^[i] N)-win k y) ≤ ∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y :=
    sum_le_sum fun _ _ => le_max_left _ _
  rw [← mul_sum,sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (it_lt i x).le] at h2
  rw [Y,max_mul_of_nonneg _ _ (L_pos i x).le,zero_mul]
  refine max_le ?_ (by positivity)
  have h3 := (le_abs_self _).trans_eq (sg_abs hσ (∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), win k y-(dd (P^[i] (x+1))-dd (P^[i] x))))
  have h4 := FL i x
  have e : L i x = (P^[i] (x+1):ℝ)-P^[i] x := rfl
  rw [← e] at h2
  have : σ*(bn (P^[i] N)-F i x)*L i x = σ*(L i x*bn (P^[i] N)-∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), win k y)+
      σ*(∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), win k y-(dd (P^[i] (x+1))-dd (P^[i] x))) := by rw [← h4]; ring
  linarith

lemma small_part (a1 : a ≤ 1/100) (k : ℕ) : 8*a*k*(2*(9/13)^2*Real.exp (2*a))^k ≤ 3.92 := by
  have h1 : 2*(9/13)^2*Real.exp (2*a) ≤ 0.98 := by
    have h2 := Real.add_one_le_exp (-(2*a))
    have h3 : Real.exp (2*a)*Real.exp (-(2*a)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    nlinarith [Real.exp_pos (2*a)]
  have h2 : (k:ℝ)*0.98^k ≤ 49 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/49 by norm_num) k
    have e : (1+1/49:ℝ)^k*0.98^k = 1 := by rw [← mul_pow]; norm_num
    have : (0:ℝ) < 0.98^k := by positivity
    nlinarith
  have h3 : (2*(9/13)^2*Real.exp (2*a))^k ≤ 0.98^k := pow_le_pow_left₀ (by positivity) h1 k
  have h4 : (0:ℝ) ≤ k*(2*(9/13)^2*Real.exp (2*a))^k := by positivity
  have h5 : (k:ℝ)*(2*(9/13)^2*Real.exp (2*a))^k ≤ 49 := (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans h2
  nlinarith

/-- *Heights*: the exponential moment for the tiles of height i ≥ 2k. -/
theorem tiles_moment (hσ : σ = 1 ∨ σ = -1) (a0 : 0 < a) (a1 : a ≤ 1/100) (hN : 180 ≤ N) (hi : 2*k ≤ i) (c0 : 0 ≤ c)
    (h : (∑ y ∈ range (P^[i] N), Real.exp (a*k*X σ k (P^[i] N) y))/P^[i] N ≤ Real.exp c) :
    ∑ x ∈ range N, w i N x*Real.exp (a*k*Y σ i N x) ≤ Real.exp (c+2) := by
  have N0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 N0
  have M0 := it_pos i N0
  have ak : 0 ≤ a*k := by positivity
  have key : ∀ x ∈ range N, w i N x*Real.exp (a*k*Y σ i N x) ≤
      Real.exp (1/4)*((∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), Real.exp (a*k*X σ k (P^[i] N) y))/P^[i] N)+
        4*a*k*2^k*Real.exp (2*a)^k/P^[i] N := by
    intro x _
    have L0 := L_pos i x
    have p1 : 0 ≤ (∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), Real.exp (a*k*X σ k (P^[i] N) y))/P^[i] N :=
      div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) M0.le
    have p2 : 0 ≤ 4*a*k*2^k*Real.exp (2*a)^k/P^[i] N := by positivity
    rcases lt_or_ge (L i x) (4*a*k*2^k) with hl | hl
    · have g1 : w i N x ≤ 4*a*k*2^k/P^[i] N := div_le_div_of_nonneg_right hl.le M0.le
      have g2 : Real.exp (a*k*Y σ i N x) ≤ Real.exp (2*a)^k := by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (Y_two hσ i N x) ak
        linarith
      have := mul_le_mul g1 g2 (Real.exp_pos _).le (by positivity)
      have e : 4*a*k*2^k/P^[i] N*Real.exp (2*a)^k = 4*a*k*2^k*Real.exp (2*a)^k/P^[i] N := by ring
      have := mul_nonneg (Real.exp_pos (1/4)).le p1
      linarith
    · have g1 := Y_tile hσ k i N x
      have card : ∑ _y ∈ Ico (P^[i] x) (P^[i] (x+1)), 1/L i x = 1 := by
        rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (it_lt i x).le]
        exact mul_one_div_cancel L0.ne'
      have g2 := jens' (S := Ico (P^[i] x) (P^[i] (x+1))) (p := fun _ => 1/L i x)
        (g := fun y => a*k*X σ k (P^[i] N) y) (fun _ _ => by positivity) card
      have e1 : ∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), 1/L i x*(a*k*X σ k (P^[i] N) y) =
          a*k*(∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y)/L i x := by
        rw [mul_sum,sum_div]; exact sum_congr rfl fun _ _ => by ring
      rw [e1,← mul_sum] at g2
      have g3 : a*k*Y σ i N x ≤ 1/4+a*k*(∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y)/L i x := by
        have g0 : a*k*Y σ i N x ≤ (1/4*L i x+a*k*(∑ y ∈ Ico (P^[i] x) (P^[i] (x+1)), X σ k (P^[i] N) y))/L i x := by
          rw [le_div_iff₀ L0]
          have := mul_le_mul_of_nonneg_left g1 ak
          linarith
        rwa [add_div,mul_div_cancel_right₀ _ L0.ne'] at g0
      have g4 := Real.exp_le_exp.2 g3
      rw [Real.exp_add] at g4
      have g5 := g4.trans (mul_le_mul_of_nonneg_left g2 (Real.exp_pos (1/4)).le)
      have g6 := mul_le_mul_of_nonneg_left g5 (w_nonneg i N x)
      refine g6.trans ((le_of_eq ?_).trans (le_add_of_nonneg_right p2))
      rw [w]; field_simp
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_tiles,sum_const,card_range,nsmul_eq_mul]
  have q1 : Real.exp (1/4) ≤ 1.3 := by
    have h1 : Real.exp (1/4)^4 ≤ 1.3^4 := by
      rw [← Real.exp_nat_mul]
      have := Real.exp_one_lt_d9
      norm_num at this ⊢; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have q2 : (N:ℝ)*(4*a*k*2^k*Real.exp (2*a)^k/P^[i] N) ≤ 3.92 := by
    have b1 := it_big i hN
    have b2 : (N:ℝ)/P^[i] N ≤ 2*((9/13)^2)^k := by
      rw [div_le_iff₀ M0]
      have e : ((9/13:ℝ)^2)^k*(13/9)^(2*k) = 1 := by rw [← pow_mul,← mul_pow]; norm_num
      have b3 : (13/9:ℝ)^(2*k) ≤ (13/9)^i := pow_le_pow_right₀ (by norm_num) hi
      have b4 : (13/9:ℝ)^(2*k)*N/2 ≤ P^[i] N := le_trans (by gcongr) b1
      calc (N:ℝ) = 2*(((9/13)^2)^k*((13/9)^(2*k)*N/2)) := by linear_combination -(N:ℝ)*e
        _ ≤ 2*(((9/13)^2)^k*P^[i] N) := by gcongr
        _ = _ := by ring
    refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b2 (show 0 ≤ 4*a*k*2^k*Real.exp (2*a)^k by positivity)))
      ((le_of_eq ?_).trans (small_part a1 k))
    · ring
    · rw [mul_pow,mul_pow]; ring
  have q3 : 1 ≤ Real.exp c := Real.one_le_exp c0
  have q4 : (6:ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith
  rw [Real.exp_add]
  have q5 := mul_le_mul q1 h (div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) M0.le) (by norm_num)
  nlinarith

/-! ### Relative entropy -/

/-- The logarithm of the factor in (3.1). -/
noncomputable def lam (N j x : ℕ) : ℝ := Real.log ((3+F j x)/(3+bn (P^[j] N)))

lemma w_log (hN : 0 < N) (st : s ≤ t) (x : ℕ) : w t N x = w s N x*Real.exp (∑ j ∈ Ico s t, lam N j x) := by
  induction t, st using Nat.le_induction with
  | base => simp
  | succ t st ih =>
    rw [sum_Ico_succ_top st,Real.exp_add,← mul_assoc,← ih,w_succ t hN,lam,Real.exp_log (ratio_pos t N x)]

lemma log_side {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hv' : v ≤ 4) : Real.log (u/v) ≤ (3*max (u-v) 0-|u-v|)/4 := by
  have v0 : 0 < v := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) v0)
  have h2 : u/v-1 = (u-v)/v := by field_simp
  rw [h2] at h1
  refine h1.trans ?_
  rcases le_total 0 (u-v) with h | h
  · rw [max_eq_left h,abs_of_nonneg h,div_le_iff₀ v0]; nlinarith
  · rw [max_eq_right h,abs_of_nonpos h,div_le_iff₀ v0]; nlinarith

lemma lam_low (N j x : ℕ) : -lam N j x ≤ (3*Y 1 j N x-|F j x-bn (P^[j] N)|)/4 := by
  have h := log_side (u := 3+bn (P^[j] N)) (v := 3+F j x) (by linarith [bn_lo (P^[j] N)]) (by linarith [F_lo j x])
    (by linarith [F_hi j x])
  rw [show 3+bn (P^[j] N)-(3+F j x) = bn (P^[j] N)-F j x by ring] at h
  rw [lam,← Real.log_inv,inv_div,Y,one_mul,abs_sub_comm]
  exact h

lemma lam_high (N j x : ℕ) : lam N j x ≤ (3*Y (-1) j N x-|F j x-bn (P^[j] N)|)/4 := by
  have h := log_side (u := 3+F j x) (v := 3+bn (P^[j] N)) (by linarith [F_lo j x]) (by linarith [bn_lo (P^[j] N)])
    (by linarith [bn_hi (P^[j] N)])
  rw [show 3+F j x-(3+bn (P^[j] N)) = F j x-bn (P^[j] N) by ring] at h
  rw [lam,Y,show -1*(bn (P^[j] N)-F j x) = F j x-bn (P^[j] N) by ring]
  exact h

lemma Y_abs (hσ : σ = 1 ∨ σ = -1) (j N x : ℕ) : Y σ j N x ≤ |F j x-bn (P^[j] N)| := by
  refine max_le ((le_abs_self _).trans ?_) (abs_nonneg _)
  rw [sg_abs hσ,abs_sub_comm]

/-- The side below: the sum of the errors has a small mean under Q_s. -/
theorem side_low (hN : 0 < N) (st : s ≤ t) (hk : 0 < a*k) (hc : 0 < c)
    (h : ∀ i, s ≤ i → i < t → ∑ x ∈ range N, w i N x*Real.exp (a*k*Y 1 i N x) ≤ Real.exp c) :
    ∑ x ∈ range N, w s N x*A s t N x ≤ 3*(2*c*Real.exp ((t-s:ℕ)*(1/(2*(a*k))))) := by
  set E : ℕ → ℝ := fun j => ∑ x ∈ range N, w s N x*Y 1 j N x with eE
  have hl : ∀ i, -∑ x ∈ range N, w s N x*∑ j ∈ Ico s i, lam N j x ≤
      (3*∑ j ∈ Ico s i, E j-∑ x ∈ range N, w s N x*A s i N x)/4 := by
    intro i
    have e : ∑ j ∈ Ico s i, E j = ∑ x ∈ range N, w s N x*∑ j ∈ Ico s i, Y 1 j N x := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [mul_sum]
    rw [e,mul_sum,← sum_sub_distrib,sum_div,← sum_neg_distrib]
    refine sum_le_sum fun x _ => ?_
    have := sum_le_sum fun j (_ : j ∈ Ico s i) => lam_low N j x
    rw [sum_neg_distrib,← sum_div,sum_sub_distrib,← mul_sum] at this
    have := mul_le_mul_of_nonneg_left this (w_nonneg s N x)
    rw [A]; linarith
  have hA : ∀ i, ∑ j ∈ Ico s i, E j ≤ ∑ x ∈ range N, w s N x*A s i N x := by
    intro i
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => Y_abs (.inl rfl) j N x) (w_nonneg s N x)
  have step : ∀ i, s ≤ i → i < t → a*k*E i ≤ (∑ j ∈ Ico s i, E j)/2+c := by
    intro i si it
    have h1 := jens (S := range N) (p := w s N) (g := fun x => a*k*Y 1 i N x+∑ j ∈ Ico s i, lam N j x) (c := c)
      (fun x _ => w_nonneg s N x) (sum_w s hN) (le_trans (le_of_eq (sum_congr rfl fun x _ => by
        rw [w_log hN si x,Real.exp_add]; ring)) (h i si it))
    have e : ∑ x ∈ range N, w s N x*(a*k*Y 1 i N x+∑ j ∈ Ico s i, lam N j x) =
        a*k*E i+∑ x ∈ range N, w s N x*∑ j ∈ Ico s i, lam N j x := by
      simp only [eE]; rw [mul_sum,← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e] at h1
    have := hl i
    have := hA i
    linarith
  have gron : ∀ i, s ≤ i → i ≤ t → ∑ j ∈ Ico s i, E j+2*c ≤ 2*c*Real.exp ((i-s:ℕ)*(1/(2*(a*k)))) := by
    intro i si
    induction i, si using Nat.le_induction with
    | base => intro _; simp
    | succ i si ih =>
      intro it
      have h1 := ih (by omega)
      have h2 := step i si (by omega)
      rw [sum_Ico_succ_top si]
      have h3 : E i ≤ (∑ j ∈ Ico s i, E j+2*c)*(1/(2*(a*k))) := by
        rw [mul_one_div,le_div_iff₀ (by positivity)]; linarith
      have h4 := Real.add_one_le_exp (1/(2*(a*k)))
      have h5 : 0 ≤ ∑ j ∈ Ico s i, E j := sum_nonneg fun j _ => sum_nonneg fun x _ =>
        mul_nonneg (w_nonneg s N x) (Y_nonneg _ _ _ _)
      rw [show i+1-s = i-s+1 by omega]
      push_cast
      rw [add_mul,one_mul,Real.exp_add,← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ∑ j ∈ Ico s i, E j+2*c by positivity)
      linarith
  have h1 := jens (S := range N) (p := w s N) (g := fun x => ∑ j ∈ Ico s t, lam N j x) (c := 0)
    (fun x _ => w_nonneg s N x) (sum_w s hN) (le_of_eq (by
      rw [Real.exp_zero,← sum_w t hN]; exact sum_congr rfl fun x _ => (w_log hN st x).symm))
  have h2 := hl t
  have h3 := gron t st le_rfl
  linarith

/-- The side above: the sum of the errors has a small mean under Q_t. -/
theorem side_high (hN : 0 < N) (st : s ≤ t) (hk : 1 ≤ a*k) (hc : 0 < c)
    (h : ∀ i, s ≤ i → i < t → ∑ x ∈ range N, w i N x*Real.exp (a*k*Y (-1) i N x) ≤ Real.exp c) :
    ∑ x ∈ range N, w t N x*A s t N x ≤ 3*(2*c*Real.exp ((t-s:ℕ)*(2*(1/(2*(a*k)))))) := by
  set E : ℕ → ℝ := fun j => ∑ x ∈ range N, w t N x*Y (-1) j N x with eE
  have hl : ∀ i, ∑ x ∈ range N, w t N x*∑ j ∈ Ico i t, lam N j x ≤
      (3*∑ j ∈ Ico i t, E j-∑ x ∈ range N, w t N x*A i t N x)/4 := by
    intro i
    have e : ∑ j ∈ Ico i t, E j = ∑ x ∈ range N, w t N x*∑ j ∈ Ico i t, Y (-1) j N x := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [mul_sum]
    rw [e,mul_sum,← sum_sub_distrib,sum_div]
    refine sum_le_sum fun x _ => ?_
    have := sum_le_sum fun j (_ : j ∈ Ico i t) => lam_high N j x
    rw [← sum_div,sum_sub_distrib,← mul_sum] at this
    have := mul_le_mul_of_nonneg_left this (w_nonneg t N x)
    rw [A]; linarith
  have hA : ∀ i, ∑ j ∈ Ico i t, E j ≤ ∑ x ∈ range N, w t N x*A i t N x := by
    intro i
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => Y_abs (.inr rfl) j N x) (w_nonneg t N x)
  have back : ∀ i, i ≤ t → ∀ x, w i N x = w t N x*Real.exp (-∑ j ∈ Ico i t, lam N j x) := fun i it x => by
    rw [w_log hN it x,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have step : ∀ i, s ≤ i → i < t → a*k*E i ≤ (∑ j ∈ Ico i t, E j)/2+c := by
    intro i si it
    have h1 := jens (S := range N) (p := w t N) (g := fun x => a*k*Y (-1) i N x-∑ j ∈ Ico i t, lam N j x) (c := c)
      (fun x _ => w_nonneg t N x) (sum_w t hN) (le_trans (le_of_eq (sum_congr rfl fun x _ => by
        rw [back i it.le x,sub_eq_add_neg,Real.exp_add]; ring)) (h i si it))
    have e : ∑ x ∈ range N, w t N x*(a*k*Y (-1) i N x-∑ j ∈ Ico i t, lam N j x) =
        a*k*E i-∑ x ∈ range N, w t N x*∑ j ∈ Ico i t, lam N j x := by
      simp only [eE]; rw [mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [e] at h1
    have := hl i
    have := hA i
    linarith
  set α := 1/(2*(a*k)) with eα
  have α0 : 0 < α := by positivity
  have α1 : α ≤ 1/2 := by rw [eα,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have gron : ∀ n, n ≤ t-s → ∑ j ∈ Ico (t-n) t, E j+2*c ≤ 2*c*Real.exp (n*(2*α)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := step (t-(n+1)) (by omega) (by omega)
      have e := sum_eq_sum_Ico_succ_bot (show t-(n+1) < t by omega) E
      rw [show t-(n+1)+1 = t-n by omega] at e
      set R := ∑ j ∈ Ico (t-n) t, E j
      set R' := ∑ j ∈ Ico (t-(n+1)) t, E j
      have h3 : E (t-(n+1)) ≤ (R'+2*c)*α := by
        rw [eα,mul_one_div,le_div_iff₀ (by positivity)]; linarith
      have h5 : 0 ≤ R := sum_nonneg fun j _ => sum_nonneg fun x _ => mul_nonneg (w_nonneg t N x) (Y_nonneg _ _ _ _)
      have h6 : (R'+2*c)*(1-α) ≤ R+2*c := by linarith
      have h7 : R'+2*c ≤ (R+2*c)*(1+2*α) := by
        have g1 : 1 ≤ (1-α)*(1+2*α) := by nlinarith
        have g0 : 0 ≤ R'+2*c := by
          by_contra hh
          push Not at hh
          nlinarith [show 0 ≤ E (t-(n+1)) from sum_nonneg fun x _ => mul_nonneg (w_nonneg t N x) (Y_nonneg _ _ _ _)]
        have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 1+2*α by positivity)
        nlinarith
      have h4 := Real.add_one_le_exp (2*α)
      push_cast
      rw [add_mul,one_mul,Real.exp_add,← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ R+2*c by positivity)
      linarith
  have h1 := jens (S := range N) (p := w t N) (g := fun x => -∑ j ∈ Ico s t, lam N j x) (c := 0)
    (fun x _ => w_nonneg t N x) (sum_w t hN) (le_of_eq (by
      rw [Real.exp_zero,← sum_w s hN]; exact sum_congr rfl fun x _ => (back s st x).symm))
  have h2 := hl s
  have h3 := gron (t-s) le_rfl
  rw [show t-(t-s) = s by omega] at h3
  simp only [mul_neg,sum_neg_distrib] at h1
  linarith

open Classical in
/-- Markov's inequality for the weights. -/
lemma markov {r : ℕ} (hN : 0 < N) {Z : ℝ} (hZ : 0 < Z) (h : ∑ x ∈ range N, w r N x*A s t N x ≤ 3*Z) :
    1/2 ≤ ∑ x ∈ (range N).filter (fun x => A s t N x ≤ 6*Z), w r N x := by
  have h1 := sum_w r hN
  rw [← sum_filter_add_sum_filter_not (range N) (fun x => A s t N x ≤ 6*Z)] at h1
  have h2 : (∑ x ∈ (range N).filter (fun x => ¬A s t N x ≤ 6*Z), w r N x)*(6*Z) ≤ 3*Z := by
    rw [sum_mul]
    refine le_trans (sum_le_sum fun x hx => ?_) ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
      mul_nonneg (w_nonneg r N x) (A_nonneg _ _ _ _)).trans h)
    exact mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hx).2).le (w_nonneg _ _ _)
  have h3 : ∑ x ∈ (range N).filter (fun x => ¬A s t N x ≤ 6*Z), w r N x ≤ 1/2 :=
    le_of_mul_le_mul_right (h2.trans_eq (by ring)) (show 0 < 6*Z by positivity)
  linarith

open Classical in
/-- Both sides: many cuts at height s have a small sum of errors. -/
theorem side (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (st : s ≤ t) (hk : 1 ≤ a*k) (hc : 0 < c)
    (h : ∀ i, s ≤ i → i < t → ∑ x ∈ range N, w i N x*Real.exp (a*k*Y σ i N x) ≤ Real.exp c) {Z : ℝ}
    (hZ : 2*c*Real.exp ((t-s:ℕ)*(2*(1/(2*(a*k))))) ≤ Z) :
    Real.exp (-(3*Z))/2 ≤ ∑ x ∈ (range N).filter (fun x => A s t N x ≤ 6*Z), w s N x := by
  have Z0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  rcases hσ with rfl | rfl
  · have h1 := side_low hN st (by linarith) hc h
    have h2 : Real.exp ((t-s:ℕ)*(1/(2*(a*k)))) ≤ Real.exp ((t-s:ℕ)*(2*(1/(2*(a*k))))) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have : 0 ≤ 1/(2*(a*k)) := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*c by positivity)
    have h4 := markov hN Z0 (h1.trans (by linarith))
    have : Real.exp (-(3*Z)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · have h1 := side_high hN st hk hc h
    have h4 := markov hN Z0 (h1.trans (by linarith))
    have h5 : ∑ x ∈ (range N).filter (fun x => A s t N x ≤ 6*Z), w t N x ≤
        (∑ x ∈ (range N).filter (fun x => A s t N x ≤ 6*Z), w s N x)*Real.exp (3*Z) := by
      rw [sum_mul]
      refine sum_le_sum fun x hx => (w_up hN st x).trans ?_
      have := (mem_filter.1 hx).2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (w_nonneg _ _ _)
    have h6 := mul_le_mul_of_nonneg_right (h4.trans h5) (Real.exp_pos (-(3*Z))).le
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at h6
    linarith

/-! ### Theorem 5 -/

/-- The arithmetic at the end of `slow`. -/
lemma finish {r ζ l m q U V T : ℝ} {k : ℕ} (h : ζ*(6+12*l/m) = r/4)
    (g : (Real.exp (-(3*(ζ*T)))/2*(13/14)^(2*k)/146)^2 ≤ 2^(2*k+2)*(U*V)*q)
    (hU : U ≤ Real.exp (l*(12*ζ*T/m))) (hV : V ≤ Real.exp (r/8*T)) (hB : bb^(2*k) ≤ Real.exp (r/8*T))
    (q0 : 0 ≤ q) (V0 : 0 ≤ V) : 1/(292^2*4)*Real.exp (-(r/2)*T) ≤ q := by
  have b0 := bb_pos
  have hb : bb^(2*k)*((13/14:ℝ)^(2*k))^2 = 2^(2*k) := by
    rw [← pow_mul,mul_comm (2*k) 2,pow_mul (13/14:ℝ) 2 (2*k),← mul_pow]
    congr 1; rw [bb]; norm_num
  have f1 := mul_le_mul_of_nonneg_left g (pow_pos b0 (2*k)).le
  have f2 : bb^(2*k)*(Real.exp (-(3*(ζ*T)))/2*(13/14)^(2*k)/146)^2 = Real.exp (-(6*ζ*T))/292^2*2^(2*k) := by
    have : Real.exp (-(6*ζ*T)) = Real.exp (-(3*(ζ*T)))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    linear_combination Real.exp (-(3*(ζ*T)))^2/292^2*hb
  rw [f2] at f1
  have f3 : Real.exp (-(6*ζ*T))/292^2 ≤ bb^(2*k)*(4*(U*V)*q) := by
    refine le_of_mul_le_mul_right (f1.trans (le_of_eq ?_)) (show (0:ℝ) < 2^(2*k) by positivity)
    rw [pow_add 2 (2*k) 2]; ring
  have f0 : U*V ≤ Real.exp (l*(12*ζ*T/m))*Real.exp (r/8*T) := mul_le_mul hU hV V0 (Real.exp_pos _).le
  have f4 : bb^(2*k)*(4*(U*V)*q) ≤ Real.exp (r/8*T)*(4*(Real.exp (l*(12*ζ*T/m))*Real.exp (r/8*T))*q) := by
    refine (mul_le_mul_of_nonneg_left ?_ (pow_pos b0 (2*k)).le).trans (mul_le_mul_of_nonneg_right hB (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) q0
  have f6 : Real.exp (r/8*T)*(Real.exp (l*(12*ζ*T/m))*Real.exp (r/8*T)) = Real.exp (r/2*T-6*ζ*T) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1
    linear_combination T*h
  have f5 : Real.exp (-(6*ζ*T))/292^2 ≤ 4*Real.exp (r/2*T-6*ζ*T)*q := by
    rw [← f6]; exact (f3.trans f4).trans_eq (by ring)
  have f7 : Real.exp (-(6*ζ*T)) = Real.exp (-(r/2)*T)*Real.exp (r/2*T-6*ζ*T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [f7] at f5
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (r/2*T-6*ζ*T))
  linarith

/-- If m* > 0, condition (T) makes p_t decay more slowly than every exponential. -/
theorem slow (hσ : σ = 1 ∨ σ = -1) (a0 : 0 < a) (a1 : a ≤ 1/100) (hT : Tail σ a) (h0 : 0 < ms) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : ℕ in atTop, Real.exp (-r*t) < pt t := by
  have hD := hT.decay hσ a0
  set A := 8/r+2 with eA
  have A2 : 2 ≤ A := by have : 0 < 8/r := by positivity
                        linarith
  have A0 : 0 < A := by linarith
  set z := min (r/16) 1 with ez
  have z0 : 0 < z := lt_min (by positivity) one_pos
  have z1 : z ≤ 1 := min_le_right _ _
  have z2 : 2*z ≤ r/8 := by have := min_le_left (r/16) 1; linarith
  set l := Real.log z⁻¹ with el
  have l0 : 0 ≤ l := Real.log_nonneg ((one_le_inv₀ z0).2 z1)
  set E := Real.exp (4*A/a)
  have E0 : 0 < E := Real.exp_pos _
  set ζ := r/(4*(6+12*l/ms)) with eζ
  have ζ0 : 0 < ζ := by positivity
  have ζ1 : ζ*(6+12*l/ms) = r/4 := by rw [eζ]; field_simp
  set η := ζ/(2*E) with eη
  have η0 : 0 < η := by positivity
  have η1 : 2*η*E = ζ := by rw [eη]; field_simp
  have tk : Tendsto (fun t : ℕ => ⌊(t:ℝ)/(2*A)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by positivity))
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/η+1/a+1)
  have last : ∀ᶠ t : ℕ in atTop, Real.exp (-r*t) < 1/(292^2*4)*Real.exp (-(r/2)*t) := by
    have h : Tendsto (fun t : ℕ => Real.exp (-(r/2)*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/(292^2*4) by norm_num)] with t ht
    rw [show -r*t = -(r/2)*t+-(r/2)*t by ring,Real.exp_add]
    exact mul_lt_mul_of_pos_right ht (Real.exp_pos _)
  filter_upwards [tk.eventually (moment hσ a0 hT η0),tk.eventually big,last,eventually_gt_atTop 0] with t h1 h2 h3 t0
  refine h3.trans_le (le_ls (ps_one t) ?_)
  set k := ⌊(t:ℝ)/(2*A)⌋₊
  have t0' : (0:ℝ) < t := Nat.cast_pos.2 t0
  have p1 : 0 < 2/η := by positivity
  have p2 : 0 < 1/a := by positivity
  have k1 : (1:ℝ) ≤ k := by linarith
  have k0 : (0:ℝ) < k := by linarith
  have k2 : (k:ℝ)*(2*A) ≤ t := by
    have := Nat.floor_le (show 0 ≤ (t:ℝ)/(2*A) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have k3 : (t:ℝ) ≤ 4*A*k := by
    have := Nat.lt_floor_add_one ((t:ℝ)/(2*A))
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  have k4 : 2 ≤ η*k := by
    have : 2/η ≤ k := by linarith
    rw [div_le_iff₀ η0] at this; linarith
  have k5 : 1 ≤ a*k := by
    have : 1/a ≤ k := by linarith
    rw [div_le_iff₀ a0] at this; linarith
  have st : 2*k < t := by
    have : (2*k:ℝ) < t := by nlinarith
    exact_mod_cast this
  have ev : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range t,
      (∑ y ∈ range (P^[i] N), Real.exp (a*k*X σ k (P^[i] N) y))/P^[i] N ≤ Real.exp (η*k) := by
    rw [eventually_all_finset]
    exact fun i _ => (it_top i).eventually h1
  refine ((choice hD t (half_pos h0)).and_eventually ev).mono ?_
  rintro N ⟨⟨hN,hb⟩,hm⟩
  have N0 : 0 < N := by omega
  have g1 : ∀ i, 2*k ≤ i → i < t → ∑ x ∈ range N, w i N x*Real.exp (a*k*Y σ i N x) ≤ Real.exp (η*k+2) :=
    fun i i1 i2 => tiles_moment hσ a0 a1 hN i1 (by positivity) (hm i (mem_range.2 i2))
  have g2 : 2*(η*k+2)*Real.exp ((t-2*k:ℕ)*(2*(1/(2*(a*k))))) ≤ ζ*t := by
    have e1 : ((t-2*k:ℕ):ℝ)*(2*(1/(2*(a*k)))) ≤ 4*A/a := by
      have : ((t-2*k:ℕ):ℝ) ≤ t := Nat.cast_le.2 (Nat.sub_le _ _)
      have e : 2*(1/(2*(a*k))) = 1/(a*k) := by field_simp
      rw [e,mul_one_div,div_le_div_iff₀ (by positivity) a0]
      nlinarith
    have e2 := Real.exp_le_exp.2 e1
    calc _ ≤ 2*(2*(η*k))*E := mul_le_mul (by linarith) e2 (Real.exp_pos _).le (by positivity)
      _ = 2*k*(2*η*E) := by ring
      _ = 2*k*ζ := by rw [η1]
      _ ≤ t*ζ := mul_le_mul_of_nonneg_right (by exact_mod_cast st.le) ζ0.le
      _ = _ := mul_comm _ _
  classical
  have g3 := side hσ N0 st.le k5 (by positivity) g1 g2
  have g4 := ps_low hN st (half_pos h0) (fun i hi => by have := (hb i (mem_Ico.1 hi).2.le).1; linarith)
    (filter_subset _ _) (fun x hx => (mem_filter.1 hx).2) z0 z1 (by positivity) g3
  have q0 : 0 ≤ ps t N := sum_nonneg fun _ _ => sq_nonneg _
  set J := ⌊6*(ζ*t)/(ms/2)⌋₊
  have b0 := bb_pos
  have r1 : z⁻¹^J ≤ Real.exp (l*(12*ζ*t/ms)) := by
    rw [← Real.exp_log (show 0 < z⁻¹ by positivity),← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := Nat.floor_le (show 0 ≤ 6*(ζ*t)/(ms/2) by positivity)
    have := mul_le_mul_of_nonneg_right this l0
    refine this.trans (le_of_eq ?_); field_simp; ring
  have r2 : (1+2*z)^t ≤ Real.exp (r/8*t) := by
    have := Real.add_one_le_exp (2*z)
    refine (pow_le_pow_left₀ (by positivity) (by linarith : 1+2*z ≤ _) t).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have r3 : bb^(2*k) ≤ Real.exp (r/8*t) := by
    rw [← Real.exp_log b0,← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have u1 := log_bb
    have u2 : (8:ℝ) ≤ r*A := by rw [eA,mul_add,mul_div_cancel₀ _ hr.ne']; linarith
    have u3 : (2*k:ℝ)*8 ≤ r*t := by
      calc (2*k:ℝ)*8 ≤ 2*k*(r*A) := by gcongr
        _ = r*(k*(2*A)) := by ring
        _ ≤ _ := by gcongr
    push_cast
    have : (2*k:ℝ)*Real.log bb ≤ 2*k*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  exact finish ζ1 g4 r1 r2 r3 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- **Theorem 5**, for the side σ. -/
theorem five (hσ : σ = 1 ∨ σ = -1) {r : ℝ} (hr : 0 < r) (hp : ∃ᶠ t : ℕ in atTop, pt t ≤ Real.exp (-r*t))
    (a0 : 0 < a) (hT : Tail σ a) : Tr.Mean 0 := by
  refine ms_zero (le_antisymm (not_lt.1 fun h0 => ?_) ms_nonneg)
  obtain ⟨t,h1,h2⟩ := (hp.and_eventually (slow hσ (lt_min a0 (by norm_num)) (min_le_right _ _)
    (hT.mono (min_le_left a (1/100))) h0 hr)).exists
  linarith

end Kol.Td
