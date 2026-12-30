import WmFreq
import WmConf
import WmSix

/-!
# structure/self-reading-model: Theorems 1 and 2 in one statement

For each D ≥ 1 one word V over {1, 2} without 111 and 222 has all the properties of both theorems, with the
rate 1/(log N)^D (stronger than the (log log N/log N)^D of the note), and has no early conflicts.
-/

namespace Kol.Wm
open Finset Filter Topology

variable {D j1 : ℕ} {X : St}

section
variable (h : Full (par D j1) X)
include h

/-- After Theorem 1: two different columns of cuts below 2^H differ in one of the first O(1+log H) digits. -/
theorem Full.columns_differ : ∃ C > 0, ∀ H : ℕ, 1 ≤ H → ∀ x y : ℕ, x < 2^H → y < 2^H → col X.W x ≠ col X.W y →
    ∃ i : ℕ, (i:ℝ) ≤ C*(1+Real.log H) ∧ col X.W x i ≠ col X.W y i := by
  obtain ⟨C,C0,hC⟩ := h.tails
  refine ⟨2*C+1,by positivity,fun H hH x y hx hy ne => ?_⟩
  have H1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have lH := Real.log_nonneg H1
  have b : ∀ x : ℕ, x < 2^H → Real.log (Real.log (x+3)) ≤ 1+Real.log H := by
    intro x hx
    have x3 : (x:ℝ)+3 ≤ Real.exp (2*H) := by
      have a : ((x+3 : ℕ):ℝ) ≤ ((4^H : ℕ):ℝ) := by
        have : 2^1 ≤ 2^H := Nat.pow_le_pow_right (by norm_num) hH
        have e : 4^H = 2^H*2^H := by rw [← mul_pow]; norm_num
        exact_mod_cast (show x+3 ≤ 4^H by rw [e]; nlinarith)
      push_cast at a
      refine a.trans ?_
      rw [mul_comm,Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have := Real.exp_one_gt_d9
      rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith
    have x0 : (1:ℝ) < x+3 := by have : (0:ℝ) ≤ x := Nat.cast_nonneg _; linarith
    have l1 : Real.log (x+3) ≤ 2*H := (Real.log_le_iff_le_exp (by linarith)).2 x3
    refine (Real.log_le_log (Real.log_pos x0) l1).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_two_lt_d9]
  by_contra! f
  apply ne
  set m := ⌈C*(2+Real.log H)⌉₊ with hm
  have m1 : C*(2+Real.log H) ≤ m := Nat.le_ceil _
  have m2 : (m:ℝ) ≤ (2*C+1)*(1+Real.log H) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C*(2+Real.log H) by positivity)
    nlinarith [mul_nonneg C0.le lH]
  have t : ∀ x : ℕ, x < 2^H → ∀ i ≥ m, col X.W x i = col X.W x m := fun x hx i hi =>
    hC x m i (le_trans (mul_le_mul_of_nonneg_left (by linarith [b x hx]) C0.le) m1) hi
  funext i
  rcases le_total i m with q | q
  · exact f i (le_trans (by exact_mod_cast q) m2)
  · rw [t x hx i q,t y hy i q]; exact f m m2

lemma Full.no_triple (i : ℕ) : ¬ (X.W i = X.W (i+1) ∧ X.W (i+1) = X.W (i+2)) :=
  (h.pre (i+2)).noTr i (h.big (i+2))

/-- The word has no early conflicts. -/
theorem Full.not_early : ¬ EarlyConf X.W := by
  rintro ⟨B,hB⟩
  obtain ⟨c,c0,n0,hc⟩ := h.conflict_lower
  have T := ((isLittleO_log_rpow_atTop c0).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
    (show (0:ℝ) < 1/(B+1) by positivity)
  obtain ⟨n,hn,a,b⟩ := (hB.and_eventually (T.and (eventually_ge_atTop (n0+1)))).exists
  refine hc n (by omega) (n^B) ?_ hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have l0 := Real.log_nonneg n1
  simp only [Function.comp,Real.norm_eq_abs] at a
  rw [abs_of_nonneg l0,abs_of_nonneg (show 0 ≤ (n:ℝ)^c by positivity),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at a
  push_cast
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  linarith

end

/-- Theorems 1 and 2 of the note, for one word. -/
theorem main (D : ℕ) (hD : 1 ≤ D) : ∃ V : ℕ → Bool,
    (∀ i, ¬ (V i = V (i+1) ∧ V (i+1) = V (i+2))) ∧
    -- Theorem 1 (a)
    (∃ C > 0, ∀ N : ℕ, 2 ≤ N → (cBad V N : ℝ)*Real.log N^D ≤ C*N) ∧
    (∃ C > 0, ∀ k N : ℕ, 2 ≤ N → (cBadTo V k N : ℝ)*Real.log N^D ≤ C*2^k*N) ∧
    -- Theorem 1 (b)
    (∀ (n : ℕ) (a : Bool) (u : ℕ → Bool), Tendsto (fun N : ℕ => (cnt V n a u N : ℝ)/N) atTop (𝓝 (1/2^(n+1)))) ∧
    (∃ C > 0, ∀ x i i' : ℕ, C*(1+Real.log (Real.log (x+3))) ≤ i → i ≤ i' → col V x i' = col V x i) ∧
    (∃ C : ℝ, ∃ N0, ∀ N ≥ N0, ((col V '' {x | x < N}).ncard : ℝ) ≤ Real.log N^C) ∧
    -- Theorem 1 (c)
    (∀ w, DB.Smooth w → ∀ b N0, ∃ x ≥ N0, x.bodd = b ∧ ws V x w.length = w) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ N : ℕ, (N:ℝ) ≤ Real.exp ((n:ℝ)^c) → ¬ Conf V n N) ∧
    (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∃ N : ℕ, (N:ℝ) ≤ Real.exp ((n:ℝ)^6) ∧ Conf V n N) ∧
    -- Theorem 1 (d)
    (∃ C > 0, ∀ N : ℕ, 2 ≤ N → (|(d (ws V 0 N) : ℝ)|)*Real.log N^D ≤ C*N) ∧
    (∀ Q : ℝ, 0 < Q → ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x y : ℕ, (x:ℝ) ≤ 2^(Q*k) → y ≤ x+2 → PW V x+2 ≤ PW V y →
      (|(dd V (it V k x) (it V k y) : ℝ)|)*(k:ℝ)^D ≤ C*((it V k y:ℝ)-it V k x)) ∧
    -- Theorem 1 (e)
    ¬ PL.Morphic V ∧
    -- Theorem 2 (i)
    (∃ C > 0, ∃ N0, ∀ N : ℕ, N0 ≤ N → ∀ n,
      (∑ q : Bool × (Fin n → Bool), |(cnt V n q.1 (fun m => if h : m < n then q.2 ⟨m,h⟩ else false) N : ℝ)/N-1/2^(n+1)|)
        *Real.log N^D ≤ C*2^n) ∧
    -- Theorem 2 (ii)
    (∀ s : ℕ → Bool, Tendsto (fun N : ℕ => (Nat.card {p // p < N ∧ ∀ m, (it V m p).bodd = s m} : ℝ)/N) atTop (𝓝 0)) ∧
    -- Theorem 2 (iii)
    (∀ w, Tendsto (fun N : ℕ => (occ V w N : ℝ)/N) atTop (𝓝 (Dk.m w))) ∧
    -- Theorem 2 (iv)
    (∀ B : ℕ, ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ x y, x < y → y ≤ n^B → ∃ z < n, V (x+z) ≠ V (y+z)) ∧
    -- no early conflicts
    ¬ EarlyConf V := by
  classical
  obtain ⟨j1,hp⟩ := exists_num (2*D)
  obtain ⟨X,h⟩ := exists_full hp
  have D1 : 1 ≤ 2*D := by omega
  have weak : ∀ N : ℕ, 3 ≤ N → Real.log N^D ≤ Real.log N^(2*D) := fun N hN => by
    refine pow_le_pow_right₀ ?_ (by omega)
    have : (3:ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- from the rate 2D to the rate D
  have two : ∀ {f : ℕ → ℝ} {C : ℝ}, 0 < C → (∀ N, 0 ≤ f N) → (∀ N : ℕ, 2 ≤ N → f N*Real.log N^(2*D) ≤ C*N) →
      (f 2 ≤ 4) → ∀ N : ℕ, 2 ≤ N → f N*Real.log N^D ≤ (C+2)*N := by
    intro f C C0 f0 hf f2 N hN
    rcases hN.eq_or_lt with rfl | q
    · have l1 : Real.log (2:ℕ) ≤ 1 := by push_cast; linarith [Real.log_two_lt_d9]
      have l0 : 0 ≤ Real.log (2:ℕ) := Real.log_natCast_nonneg _
      have a : Real.log (2:ℕ)^D ≤ 1 := pow_le_one₀ l0 l1
      have := mul_le_mul f2 a (by positivity) (by norm_num)
      push_cast at this ⊢; linarith
    · refine (mul_le_mul_of_nonneg_left (weak N q) (f0 N)).trans ((hf N hN).trans ?_)
      have : (0:ℝ) ≤ N := Nat.cast_nonneg _
      linarith
  have small : ∀ k, (cBadTo X.W k 2 : ℝ) ≤ 4 := fun k => by
    have : cBadTo X.W k 2 ≤ 2 := by unfold cBadTo; exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this.trans (by norm_num)
  refine ⟨X.W,h.no_triple,?_,?_,fun n a u => h.strings D1 n a u,h.tails,h.columns,
    fun w hw b N0 => h.smooth_both D1 hw b N0,h.conflict_lower,h.conflict_upper D1,?_,?_,h.not_morphic,
    h.law le_rfl,fun s => h.one_column D1 s,fun w => h.frequency D1 w,h.windows,h.not_early⟩
  · obtain ⟨C,C0,hC⟩ := h.bad
    refine ⟨C+2,by positivity,two C0 (fun N => Nat.cast_nonneg _) hC ?_⟩
    have : cBad X.W 2 ≤ 2 := by unfold cBad; exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this.trans (by norm_num)
  · obtain ⟨C,C0,hC⟩ := h.badTo
    refine ⟨C+2,by positivity,fun k N hN => ?_⟩
    have p : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    refine (two (C := C*2^k) (by positivity) (fun N => Nat.cast_nonneg _) (hC k) (small k) N hN).trans ?_
    have : (0:ℝ) ≤ N := Nat.cast_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ this
    linarith
  · obtain ⟨C,C0,hC⟩ := h.bias
    refine ⟨C+2,by positivity,two C0 (fun N => abs_nonneg _) hC ?_⟩
    have e : ∀ a b : Bool, (|((d [a,b] : ℤ):ℝ)|) ≤ 4 := fun a b => by
      have : |d [a,b]| ≤ 4 := by revert a b; decide
      exact_mod_cast this
    exact e (X.W (0+0)) (X.W (0+1))
  · intro Q Q0
    obtain ⟨C,C0,hC⟩ := h.bias_tiles Q0
    refine ⟨C,C0,fun k hk x y h1 h2 h3 => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hC k hk x y h1 h2 h3)⟩
    exact pow_le_pow_right₀ (by exact_mod_cast hk) (by omega)

end Kol.Wm
