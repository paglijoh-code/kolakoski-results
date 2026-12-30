import LlHand
import RmTile
import TrSix

/-!
# `structure/two-decays`, §§1–3: definitions, tiles and weights

* `W k N`, `Dw k`: the mean window error and its upper limit D_k;
* `ty t x`: the type with t digits of the cut x; `ps t N`, `pt t`: the sum of squared shares, p_t;
* `L t x`, `F t x`: length and bias of the t-tile of x; `w t N x`: the weight of x under Q_t;
* `del t N`, `de t`: the mean error δ_t(N) and its upper limit.

A law Q_t on types is the sum of the weights `w t N x` over the cuts x < N of the type.
-/
namespace Kol.Td
open Kol Filter Topology Finset
open Kol.Rm (be be_mul be_abs)
open Kol.Tr (dd dd_seg dd_abs P_dd)

/-- The bias of the beginning with M letters, β_M. -/
noncomputable def bn (M : ℕ) : ℝ := be (seg 0 M)
/-- The bias of the window of 2^k letters after the cut x. -/
noncomputable def win (k x : ℕ) : ℝ := be (seg x (x+2^k))
/-- The mean window error. -/
noncomputable def W (k N : ℕ) : ℝ := (∑ x ∈ range N, |win k x-bn N|)/N
/-- D_k. -/
noncomputable def Dw (k : ℕ) : ℝ := limsup (W k) atTop
/-- The type with t digits of a cut. -/
def ty (t x : ℕ) : Bool × List Bool := (Kol.k x,phs t x)
/-- The share of a type below N. -/
noncomputable def share (t N : ℕ) (u : Bool × List Bool) : ℝ := (((range N).filter fun x => ty t x = u).card:ℝ)/N
/-- The sum of the squared shares: two independent cuts below N have the same type. -/
noncomputable def ps (t N : ℕ) : ℝ := ∑ u ∈ (range N).image (ty t), share t N u^2
/-- p_t. -/
noncomputable def pt (t : ℕ) : ℝ := limsup (ps t) atTop
/-- The length of the t-tile. -/
noncomputable def L (t x : ℕ) : ℝ := (P^[t] (x+1):ℝ)-P^[t] x
/-- The bias of the t-tile. -/
noncomputable def F (t x : ℕ) : ℝ := be (seg (P^[t] x) (P^[t] (x+1)))
/-- The weight of the cut x under Q_t. -/
noncomputable def w (t N x : ℕ) : ℝ := L t x/P^[t] N
/-- δ_t(N). -/
noncomputable def del (t N : ℕ) : ℝ := ∑ x ∈ range N, w t N x*|F t x-bn (P^[t] N)|
/-- δ_t. -/
noncomputable def de (t : ℕ) : ℝ := limsup (del t) atTop

lemma be_dd {a b : ℕ} (h : a ≤ b) : be (seg a b)*((b:ℝ)-a) = dd b-dd a := by
  have := be_mul (seg a b)
  rw [length_seg,Nat.cast_sub h] at this
  rw [this,dd_seg h]

lemma dd_zero : dd 0 = 0 := by simp [dd,seg_self,d]

lemma bn_mul (M : ℕ) : bn M*M = dd M := by
  have := be_dd (Nat.zero_le M); rwa [Nat.cast_zero,sub_zero,dd_zero,sub_zero] at this

lemma bn_abs (M : ℕ) : |bn M| ≤ 1 := be_abs _
lemma win_abs (k x : ℕ) : |win k x| ≤ 1 := be_abs _
lemma F_abs (t x : ℕ) : |F t x| ≤ 1 := be_abs _

lemma dd_diff {a b : ℕ} (h : a ≤ b) : |dd b-dd a| ≤ (b:ℝ)-a := by
  have hb : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.2 (Nat.cast_le.2 h)
  rw [← be_dd h,abs_mul,abs_of_nonneg hb]
  exact mul_le_of_le_one_left hb (be_abs _)

/-! ### Tiles -/

lemma it_lt (t x : ℕ) : P^[t] x < P^[t] (x+1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact RO.P_strictMono ih

lemma it_zero (t : ℕ) : P^[t] 0 = 0 := Function.iterate_fixed P_zero t

lemma L_one (t x : ℕ) : 1 ≤ L t x := by
  have := (Nat.cast_le (α := ℝ)).2 (it_lt t x)
  rw [Nat.cast_succ] at this; rw [L]; linarith

lemma L_pos (t x : ℕ) : 0 < L t x := one_pos.trans_le (L_one t x)

lemma FL (t x : ℕ) : F t x*L t x = dd (P^[t] (x+1))-dd (P^[t] x) := be_dd (it_lt t x).le

lemma L_succ (t x : ℕ) : L (t+1) x = L t x*((3+F t x)/2) := by
  have h1 := P_dd (P^[t] (x+1))
  have h2 := P_dd (P^[t] x)
  have h3 := FL t x
  have h4 : L t x = (P^[t] (x+1):ℝ)-P^[t] x := rfl
  rw [L,Function.iterate_succ_apply',Function.iterate_succ_apply']
  linarith

lemma sum_L (t N : ℕ) : ∑ x ∈ range N, L t x = P^[t] N := by
  have := sum_range_sub (fun x => (P^[t] x:ℝ)) N
  simp only [L]; rw [this,it_zero]; simp

lemma sum_LF (t N : ℕ) : ∑ x ∈ range N, L t x*F t x = bn (P^[t] N)*P^[t] N := by
  have := sum_range_sub (fun x => dd (P^[t] x)) N
  rw [it_zero,dd_zero,sub_zero] at this
  rw [bn_mul,← this]
  exact sum_congr rfl fun x _ => by rw [mul_comm,FL]

lemma it_pos (t : ℕ) {N : ℕ} (h : 0 < N) : (0:ℝ) < P^[t] N := by
  have := (it_zero t).symm.trans_lt ((RO.P_strictMono.iterate t) h)
  exact Nat.cast_pos.2 this

lemma P_bn (M : ℕ) : 2*(P M:ℝ) = M*(3+bn M) := by
  have := P_dd M; have := bn_mul M; linarith

lemma w_pos (t : ℕ) {N : ℕ} (h : 0 < N) (x : ℕ) : 0 < w t N x := div_pos (L_pos t x) (it_pos t h)

lemma sum_w (t : ℕ) {N : ℕ} (h : 0 < N) : ∑ x ∈ range N, w t N x = 1 := by
  simp only [w]; rw [← sum_div,sum_L,div_self (it_pos t h).ne']

lemma sum_wF (t : ℕ) {N : ℕ} (h : 0 < N) : ∑ x ∈ range N, w t N x*F t x = bn (P^[t] N) := by
  have := sum_LF t N
  have h0 := (it_pos t h).ne'
  rw [(eq_div_iff h0).2 this.symm,sum_div]
  exact sum_congr rfl fun x _ => by rw [w]; ring

lemma F_lo (t x : ℕ) : -1 ≤ F t x := (abs_le.1 (F_abs t x)).1
lemma F_hi (t x : ℕ) : F t x ≤ 1 := (abs_le.1 (F_abs t x)).2
lemma bn_lo (M : ℕ) : -1 ≤ bn M := (abs_le.1 (bn_abs M)).1
lemma bn_hi (M : ℕ) : bn M ≤ 1 := (abs_le.1 (bn_abs M)).2

/-- (3.1), read at single cuts. -/
lemma w_succ (t : ℕ) {N : ℕ} (h : 0 < N) (x : ℕ) :
    w (t+1) N x = w t N x*((3+F t x)/(3+bn (P^[t] N))) := by
  have h1 := P_bn (P^[t] N)
  have h2 : 3+bn (P^[t] N) ≠ 0 := by have := bn_lo (P^[t] N); linarith
  have h3 := (it_pos t h).ne'
  have h4 : (P^[t+1] N:ℝ) = P^[t] N*(3+bn (P^[t] N))/2 := by
    rw [Function.iterate_succ_apply']; linarith
  rw [w,w,h4,L_succ]; field_simp

/-! ### Sibling signs -/

lemma tile_word (t x : ℕ) : seg (P^[t] x) (P^[t] (x+1)) = Wf [Kol.k x] (phs t x) := by
  rw [← Wf_seg t (Nat.le_succ x),seg_single]

lemma phs_last (t x : ℕ) : phs (t+1) x = phs t x++[(P^[t] x).bodd] := by
  simp [phs,List.range_succ]

lemma phs_eq {t x y : ℕ} : phs t x = phs t y ↔ ∀ i < t, (P^[i] x).bodd = (P^[i] y).bodd := by
  simp [phs,List.map_inj_left]

/-- The bias and the length of a tile depend on the type only. -/
lemma F_ty {t x y : ℕ} (h : ty t x = ty t y) : F t x = F t y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ty] at h1 h2
  rw [F,F,tile_word,tile_word,h1,h2]

/-- Changing only the last digit changes the sign of the bias. -/
lemma sibling {t x y : ℕ} (h : ty t x = ty t y) (hd : (P^[t] x).bodd ≠ (P^[t] y).bodd) :
    F (t+1) y = -F (t+1) x := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ty] at h1 h2
  have h3 : (P^[t] y).bodd = !(P^[t] x).bodd := by
    revert hd; cases (P^[t] x).bodd <;> cases (P^[t] y).bodd <;> simp
  rw [F,F,tile_word,tile_word,phs_last,phs_last,Wf_snoc,Wf_snoc,h1,h2,h3,E_not_map,be,be,d_map_not]
  push_cast; rw [List.length_map]; ring

/-! ### Growth -/

lemma it_up (s : ℕ) {u v : ℕ} (h : u ≤ v) : (P^[s] v:ℝ)-P^[s] u ≤ (14/9)^s*((v:ℝ)-u+72)-72 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have := (Ll.band_hand _ _ ((RO.P_strictMono.monotone.iterate s) h)).2
    linarith

lemma it_down (s : ℕ) {u v : ℕ} (h : u ≤ v) : (13/9)^s*((v:ℝ)-u-90)+90 ≤ (P^[s] v:ℝ)-P^[s] u := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have := (Ll.band_hand _ _ ((RO.P_strictMono.monotone.iterate s) h)).1
    linarith

lemma L_le (s x : ℕ) : L s x ≤ 73*(14/9)^s := by
  have := it_up s (Nat.le_succ x)
  rw [Nat.succ_eq_add_one] at this
  push_cast at this; rw [L]
  linarith

lemma it_big (s : ℕ) {N : ℕ} (h : 180 ≤ N) : (13/9)^s*(N:ℝ)/2 ≤ P^[s] N := by
  have := it_down s (Nat.zero_le N)
  rw [it_zero] at this
  have h1 : (180:ℝ) ≤ N := by exact_mod_cast h
  have h2 : (0:ℝ) < (13/9)^s := by positivity
  push_cast at this
  nlinarith

/-- The first fact: |#2-#1| ≤ n/9+80. -/
lemma dd_ninth {a b : ℕ} (h : a ≤ b) : |dd b-dd a| ≤ ((b:ℝ)-a)/9+80 := by
  have h1 := P_dd a
  have h2 := P_dd b
  have h3 := Ll.band_hand a b h
  rw [abs_le]; constructor <;> linarith [h3.1,h3.2]

/-! ### Windows -/

lemma win_mul (k x : ℕ) : win k x*2^k = dd (x+2^k)-dd x := by
  have := be_dd (Nat.le_add_right x (2^k))
  push_cast at this; rw [win]; linarith

/-- The mean of the window biases over the cuts of a block is the bias of the block, up to n. -/
lemma win_sum (k : ℕ) {a b : ℕ} (h : a ≤ b) : |∑ x ∈ Ico a b, win k x-(dd b-dd a)| ≤ 2^k := by
  have key : ∀ n : ℕ, |∑ x ∈ Ico a b, (dd (x+n)-dd x)-n*(dd b-dd a)| ≤ (n:ℝ)*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ∑ x ∈ Ico a b, (dd (x+(n+1))-dd x) = ∑ x ∈ Ico a b, (dd (x+n)-dd x)+(dd (b+n)-dd (a+n)) := by
        have := sum_Ico_sub (fun x => dd (x+n)) h
        rw [← this,← sum_add_distrib]
        exact sum_congr rfl fun x _ => by rw [show x+(n+1) = x+1+n by ring]; ring
      have h1 := dd_diff (Nat.le_add_right a n)
      have h2 := dd_diff (Nat.le_add_right b n)
      push_cast at h1 h2 ⊢
      rw [e,abs_le]
      rw [abs_le] at ih h1 h2
      constructor <;> nlinarith [h1.1,h1.2,h2.1,h2.2,ih.1,ih.2]
  have h2 : (0:ℝ) < 2^k := by positivity
  have := key (2^k)
  simp only [← win_mul] at this
  rw [← sum_mul] at this
  push_cast at this
  rw [show (∑ x ∈ Ico a b, win k x)*2^k-2^k*(dd b-dd a) = 2^k*(∑ x ∈ Ico a b, win k x-(dd b-dd a)) by ring,
    abs_mul,abs_of_pos h2] at this
  exact le_of_mul_le_mul_left this h2

/-- A block compared with a number: the error is at most the mean window error. -/
lemma win_block (k : ℕ) (c : ℝ) {a b : ℕ} (h : a ≤ b) :
    |dd b-dd a-c*((b:ℝ)-a)| ≤ ∑ x ∈ Ico a b, |win k x-c|+2^k := by
  have h1 := win_sum k h
  have h2 := abs_sum_le_sum_abs (fun x => win k x-c) (Ico a b)
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h] at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- The tiles fill the beginning. -/
lemma sum_tiles (t N : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range N, ∑ y ∈ Ico (P^[t] x) (P^[t] (x+1)), f y = ∑ y ∈ range (P^[t] N), f y := by
  induction N with
  | zero => simp [it_zero]
  | succ N ih =>
    rw [sum_range_succ,ih,range_eq_Ico,sum_Ico_consecutive _ (Nat.zero_le _) (it_lt t N).le,← range_eq_Ico]

/-- (4.1), before the limit. -/
lemma del_le (t k : ℕ) {N : ℕ} (h : 0 < N) : del t N ≤ W k (P^[t] N)+2^k*N/P^[t] N := by
  have h0 := it_pos t h
  have e : ∀ x, w t N x*|F t x-bn (P^[t] N)| ≤
      (∑ y ∈ Ico (P^[t] x) (P^[t] (x+1)), |win k y-bn (P^[t] N)|+2^k)/P^[t] N := by
    intro x
    have h1 := win_block k (bn (P^[t] N)) (it_lt t x).le
    rw [w,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    refine le_trans (le_of_eq ?_) h1
    rw [← FL,← abs_of_pos (L_pos t x),← abs_mul,abs_of_pos (L_pos t x)]
    congr 1; rw [L]; ring
  refine (sum_le_sum fun x _ => e x).trans (le_of_eq ?_)
  rw [← sum_div,sum_add_distrib,sum_tiles,W,sum_const,card_range,nsmul_eq_mul]; ring

end Kol.Td
