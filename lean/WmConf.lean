import WmTile
import WmMor

/-!
# structure/self-reading-model: no early conflicts (Theorem 1 (c)), different windows (Theorem 2 (iv)),
and "not morphic" (Theorem 1 (e))
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St}

section
variable (h : Full (par D j1) X)
include h

lemma Full.A_third (j : ℕ) : 4*A X.W j ≤ 3*A X.W (j+1)+2 := by
  have a := A_ge X.W j
  have k := grow_it (h.pre j).noTr (show 0+(2+(A X.W j-2)) ≤ A X.W j by omega) 1 (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [it_zero]; exact A_mono _ (by omega))
  rw [A_succ]
  simp only [it_succ,it_zero,PW_zero,pow_one] at k
  omega

lemma Full.A_lt (j : ℕ) : A X.W j < A X.W (j+1) := by
  have := h.A_third j; have := A_ge X.W j; omega

/-- The block over a letter behind the cut z ≥ 384 of level j has at most (j+1)^K letters. -/
lemma Full.short {K : ℕ} (hK : K = 7*(2*D+1)+41) {z : ℕ} (hz : 384 ≤ z) : ∃ b b' j : ℕ, Nx X.B b b' ∧ 384 ≤ b ∧ b ≤ z ∧ z < b' ∧ b' < A X.W (z+2) ∧
    (j:ℝ) ≤ 4*Real.log z ∧ b' ≤ b+(j+1)^K := by
  have A0 : A X.W 0 = 256 := rfl
  have A1 := (h.pre 0).1.A1
  obtain ⟨j,a,b⟩ := h.lev z (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
    subst e
    rw [zero_add] at b; omega
  obtain ⟨b1,b2,k,k1,k2,k3,k4⟩ := (h.pre (i+1)).nx le_rfl a b
  have s := ((h.pre (i+1)).size le_rfl k k1 k4).2
  have u : hi (par D j1) i ≤ (i+2)^K := by rw [hK]; exact hi_le i
  have m : A X.W 1 ≤ A X.W (i+1) := A_mono _ (by omega)
  have t : A X.W (i+1+1) ≤ A X.W (z+1) := A_mono _ (by
    have : ∀ n, n+256 ≤ A X.W n := fun n => by
      induction n with
      | zero => omega
      | succ n ih => have := h.A_lt n; omega
    have := this (i+1); omega)
  have t2 := h.A_lt (z+1)
  refine ⟨b1,b2,i+1,k,by omega,k2,k3,(k4.trans t).trans_lt t2,h.lev_log a,s.trans ?_⟩
  exact Nat.add_le_add_left u b1

/-- A word that is longer than the blocks below N has the same parity at all its places below N. -/
lemma Full.no_conf {K : ℕ} (hK : K = 7*(2*D+1)+41) {n N m : ℕ} (hm : ∀ z : ℕ, 384 ≤ z → z ≤ N → ∀ j : ℕ, (j:ℝ) ≤ 4*Real.log z → (j+1)^K ≤ m)
    (hn : m+400 ≤ n) : ¬ Conf X.W n N := by
  rintro ⟨x,y,p,hx,hy,e⟩
  have w : ∀ i < n, X.W (x+i) = X.W (y+i) := fun i hi => by
    have := congrArg (fun l => l.getD i false) e
    simpa only [ws_getD hi] using this
  obtain ⟨b,b',j,k,k1,k2,k3,k4,k5,k6⟩ := h.short hK (z := x+384) (by omega)
  have l := hm (x+384) (by omega) (by omega) j k5
  have big : b' < A X.W (x+384+1+1) := k4
  have mk := (h.pre (x+384+1)).mark' k.2.1 (by omega) big
  have ev := (h.pre (x+384+1)).even k.2.1 big.le
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ b' by omega)
  have mk2 : ∀ i < 13, X.W (y+r+i) ≠ X.W (y+r+i+1) := fun i hi => by
    have := mk i hi
    rw [show b'-1+i = x+(r+i) by omega,show x+(r+i)+1 = x+(r+i+1) by omega,w _ (by omega),w _ (by omega)] at this
    rwa [show y+r+i = y+(r+i) by omega,show y+(r+i)+1 = y+(r+i+1) by omega]
  have g := h.big (y+r+14)
  have M := ((h.pre (y+r+14)).mark (x := y+r) (by omega) mk2).1
  have ev2 := (h.pre (y+r+14)).even M (by omega)
  apply p
  rw [hr,Nat.bodd_add,Nat.bodd_add] at ev
  rw [Nat.bodd_add,Nat.bodd_add] at ev2
  revert ev ev2
  cases x.bodd <;> cases y.bodd <;> cases r.bodd <;> decide

/-- Theorem 1 (c), the lower bound: no conflict of length n lies below exp(n^c). -/
theorem Full.conflict_lower : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ N : ℕ,
    (N:ℝ) ≤ Real.exp ((n:ℝ)^c) → ¬ Conf X.W n N := by
  obtain ⟨K,hK⟩ : ∃ K, K = 7*(2*D+1)+41 := ⟨_,rfl⟩
  refine ⟨1/(K+1),by positivity,⌈((5:ℝ)^K+401)^(K+1)⌉₊,fun n hn N hN => ?_⟩
  set t : ℝ := (n:ℝ)^(1/((K:ℝ)+1)) with ht
  have t0 : 0 ≤ t := by positivity
  have tn : t^(K+1) = n := by
    rw [ht,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    push_cast
    rw [one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hn : ((5:ℝ)^K+401)^(K+1) ≤ t^(K+1) := by rw [tn]; exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have t1 : (5:ℝ)^K+401 ≤ t := le_of_pow_le_pow_left₀ (by omega) t0 hn
  have p5 : (1:ℝ) ≤ 5^K := one_le_pow₀ (by norm_num)
  have tK : (1:ℝ) ≤ t^K := one_le_pow₀ (by linarith)
  refine h.no_conf hK (m := ⌊(5*t)^K⌋₊) (fun z z1 z2 j hj => ?_) ?_
  · refine Nat.le_floor ?_
    push_cast
    have z0 : (0:ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have : Real.log z ≤ t := by
      rw [Real.log_le_iff_le_exp z0]
      exact le_trans (by exact_mod_cast z2) hN
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith
  · clear_value t
    have f : ((⌊(5*t)^K⌋₊ : ℕ):ℝ) ≤ 5^K*t^K := by
      rw [← mul_pow]; exact Nat.floor_le (by positivity)
    have : ((⌊(5*t)^K⌋₊+400 : ℕ):ℝ) ≤ n := by
      rw [← tn,pow_succ]
      rw [Nat.cast_add]
      push_cast
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ t^K by positivity)
      nlinarith
    exact_mod_cast this

/-- Theorem 2 (iv): for each B and all large n the words of n letters at the cuts 0, …, n^B are all different. -/
theorem Full.windows (B : ℕ) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ x y, x < y → y ≤ n^B →
    ∃ z < n, X.W (x+z) ≠ X.W (y+z) := by
  obtain ⟨K,hK⟩ : ∃ K, K = (par D j1).K := ⟨_,rfl⟩
  -- (j+2)^K ≤ n/4 for the levels below n^B+n
  obtain ⟨C,C0,hC⟩ := log_pow_le K
  obtain ⟨m0,hm0⟩ := exists_nat_ge (16*((4*(B+1)+7)^K*C)+1)
  refine ⟨m0^2+A X.W (j1+2)*4+300*4,fun n hn x y hxy hy => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n2 : 1200 ≤ n := by omega
  -- the level of the middle
  set v := y+n/2 with hv
  have vb : A X.W (j1+2) ≤ v := by omega
  obtain ⟨j',a,b⟩ := h.lev v ((A_ge _ _).trans vb)
  have jj : j1+2 ≤ j' := by
    by_contra f
    have := A_mono X.W (show j'+1 ≤ j1+2 by omega)
    omega
  have vn : v ≤ n^(B+1)*2 := by
    have : n^B ≤ n^(B+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : n ≤ n^(B+1) := Nat.le_self_pow (by omega) n
    omega
  have jl : ((j':ℝ)+3) ≤ (4*(B+1)+7)*Real.log n := by
    have q := h.lev_log a
    have v0 : (0:ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have l1 : Real.log v ≤ (B+1)*Real.log n+Real.log 2 := by
      calc Real.log v ≤ Real.log ((n:ℝ)^(B+1)*2) := Real.log_le_log v0 (by exact_mod_cast vn)
        _ = _ := by rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow]; push_cast; ring
    have l2 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : (1200:ℝ) ≤ n := by exact_mod_cast n2
      linarith [Real.exp_one_lt_d9]
    have := Real.log_two_lt_d9
    nlinarith
  have sm : ∀ i ≤ j'+1, (i+2)^K*16 ≤ n := by
    intro i hi
    have a1 : ((i:ℝ)+2)^K ≤ ((4*(B+1)+7)*Real.log n)^K := by
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ jl) _
      have : (i:ℝ) ≤ j'+1 := by exact_mod_cast hi
      linarith
    have a2 := hC n n1
    have a3 : (m0:ℝ) ≤ √n := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast (by omega : m0^2 ≤ n)
    have s0 : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
    have a4 : √(n:ℝ)*√n = n := Real.mul_self_sqrt (by linarith)
    have a5 : ((4*((B:ℝ)+1)+7)*Real.log n)^K ≤ (4*(B+1)+7)^K*(C*√n) := by
      rw [mul_pow]; gcongr
    have a6 := mul_le_mul_of_nonneg_right (hm0.trans a3) s0
    have : (((i+2)^K*16 : ℕ):ℝ) ≤ n := by
      push_cast
      nlinarith
    exact_mod_cast this
  -- an interval inside one level
  have key : ∃ i ≥ j1, ∃ x', i ≤ j'+1 ∧ y ≤ x' ∧ A X.W (i+1) ≤ x' ∧ x'+(i+2)^K ≤ A X.W (i+2) ∧ x'+(i+2)^K ≤ y+n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j' by omega)
    by_cases c : v+(i+2)^K ≤ A X.W (i+2)
    · have := sm i (by omega)
      exact ⟨i,by omega,v,by omega,by omega,a,c,by omega⟩
    · have s1 := sm i (by omega)
      have s2 := sm (i+1) (by omega)
      have b : v < A X.W (i+2) := b
      refine ⟨i+1,by omega,A X.W (i+2),by omega,by omega,le_rfl,?_,by omega⟩
      -- the next level is long enough
      by_contra f
      have r := h.A_third (i+2)
      have f : ¬ A X.W (i+2)+(i+1+2)^K ≤ A X.W (i+2+1) := f
      omega
  obtain ⟨i,i1,x',i2,i3,i4,i5,i6⟩ := key
  obtain ⟨z,z1,z2⟩ := (h.tst i i1).two x' (y-x) i4 (by rw [← hK]; exact i5) (by omega) (by omega)
  rw [← hK] at z1
  refine ⟨x'+z-y,by omega,?_⟩
  rw [show x+(x'+z-y) = x'+z-(y-x) by omega,show y+(x'+z-y) = x'+z by omega]
  exact z2.symm

/-- Theorem 1 (e): the word is not morphic. -/
theorem Full.not_morphic : ¬ PL.Morphic X.W := by
  obtain ⟨n0,h0⟩ := h.windows 3
  exact not_morphic_of_windows ⟨n0,fun n hn s t h1 h2 => h0 n hn s t h1 h2.le⟩

end

end Kol.Wm
