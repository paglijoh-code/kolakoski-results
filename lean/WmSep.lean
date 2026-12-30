import WmBias

/-!
# structure/self-reading-model, 4.4: Lemma 3 and Theorem 1 (d), second part
-/

namespace Kol.Wm

variable {D j1 : ℕ} {X : St}

/-- The time of capture is small against h. -/
lemma tc_small (p : Par) {Q : ℝ} (Q0 : 0 < Q) : ∃ H0 : ℝ, ∀ h : ℝ, H0 ≤ h → ∀ j : ℕ, (j:ℝ) ≤ 4*(Q*h+2) →
    ((tc p (j+258)+256 : ℕ) : ℝ) ≤ h/2 := by
  set e : ℝ := (p.E:ℝ)+1 with he
  have e0 : 0 < e := by positivity
  set a := 576*e*Q with ha
  have a0 : 0 < a := by positivity
  refine ⟨4*(448+18*e+36*e*(273/a+Real.log a-1)),fun h hh j hj => ?_⟩
  have c := clog_le_log (n := j+258+7) (by omega)
  have l : Real.log ((j+258+7 : ℕ):ℝ) ≤ (4*Q*h+273)/a+Real.log a-1 := by
    set n : ℝ := ((j+258+7 : ℕ):ℝ) with hn
    have n0 : 0 < n := by rw [hn]; positivity
    have n1 : n ≤ 4*Q*h+273 := by rw [hn]; push_cast; linarith
    have := Real.log_le_sub_one_of_pos (show 0 < n/a by positivity)
    rw [Real.log_div n0.ne' a0.ne'] at this
    have : n/a ≤ (4*Q*h+273)/a := by gcongr
    linarith
  have q : 36*e*((4*Q*h+273)/a) = h/4+36*e*(273/a) := by rw [ha]; field_simp; ring
  unfold tc; push_cast
  have := mul_le_mul_of_nonneg_left c (show 0 ≤ 18*e by positivity)
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ 36*e by positivity)
  push_cast at *
  nlinarith

section
variable (h : Full (par D j1) X)
include h

/-- Lemma 3: after k steps two cuts with a stretch 2, 11, 12 or 21 between them are at least (4/3)^(k/2) apart,
uniformly for x ≤ 2^(Qk). Here `it W k x` is P^k(x). -/
theorem Full.lemma_three {Q : ℝ} (Q0 : 0 < Q) : ∃ H0 : ℝ, ∀ k : ℕ, H0 ≤ k → ∀ x y : ℕ, (x:ℝ) ≤ 2^(Q*k) →
    y ≤ x+2 → PW X.W x+2 ≤ PW X.W y → ((4:ℝ)/3)^((k:ℝ)/2) ≤ (it X.W k y:ℝ)-it X.W k x := by
  obtain ⟨H0,hH⟩ := tc_small (par D j1) Q0
  refine ⟨max H0 1,fun k hk x y hx hy hxy => ?_⟩
  have k1 : (1:ℝ) ≤ k := (le_max_right _ _).trans hk
  obtain ⟨j,j1,j2⟩ : ∃ j : ℕ, (j:ℝ) ≤ 4*(Q*k+2) ∧ y < A X.W (j+1) := by
    rcases Nat.lt_or_ge y 256 with c | c
    · exact ⟨0,by push_cast; positivity,c.trans_le (A_ge _ _)⟩
    · obtain ⟨j,a,b⟩ := h.lev' y c
      refine ⟨j,(h.lev_log a).trans ?_,b⟩
      have y0 : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
      gcongr
      have : (y:ℝ) ≤ 2^(Q*k+2) := by
        have a1 : (y:ℝ) ≤ x+2 := by exact_mod_cast hy
        have a2 : (1:ℝ) ≤ 2^(Q*k) := Real.one_le_rpow (by norm_num) (by positivity)
        rw [Real.rpow_add (by norm_num)]; norm_num; linarith
      calc _ ≤ Real.log (2^(Q*k+2)) := Real.log_le_log y0 this
        _ = (Q*k+2)*Real.log 2 := Real.log_rpow (by norm_num) _
        _ ≤ (Q*k+2)*1 := by gcongr; linarith [Real.log_two_lt_d9]
        _ = _ := mul_one _
  have t := hH k ((le_max_left _ _).trans hk) j j1
  generalize hτ : tc (par D _) (j+258)+256 = τ at t
  have τk : τ ≤ k := by
    have : (τ:ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' τk
  have s := h.separate j2 hxy hτ.symm r
  have s' : 125*((4:ℝ)/3)^r ≤ (it X.W (r+τ) y:ℝ)-it X.W (r+τ) x := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  refine le_trans ?_ s'
  have r1 : ((r+τ : ℕ):ℝ)/2 ≤ r := by push_cast at t ⊢; linarith
  calc _ ≤ ((4:ℝ)/3)^(r:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) r1
    _ = ((4:ℝ)/3)^r := Real.rpow_natCast _ _
    _ ≤ _ := by have : (0:ℝ) < (4/3)^r := by positivity
                linarith

/-- Theorem 1 (d), second part: if the stretch from the cut x to the cut y is 2, 11, 12 or 21 and x ≤ 2^(Qk),
then W(P^k(x), P^k(y)] has the bias O(1/k^D). -/
theorem Full.bias_tiles {Q : ℝ} (Q0 : 0 < Q) : ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ x y : ℕ, (x:ℝ) ≤ 2^(Q*k) →
    y ≤ x+2 → PW X.W x+2 ≤ PW X.W y →
    (|(dd X.W (it X.W k x) (it X.W k y) : ℝ)|)*(k:ℝ)^D ≤ C*((it X.W k y:ℝ)-it X.W k x) := by
  obtain ⟨H0,hH⟩ := h.lemma_three Q0
  obtain ⟨C,C0,hC⟩ := h.balance (16*(Q+3)) (by positivity)
  set H := max H0 16 with hHd
  have H16 : 16 ≤ H := le_max_right _ _
  refine ⟨C*16^D*(1+D.factorial)+H^D,by positivity,fun k k1 x y hx hy hxy => ?_⟩
  have xy : x ≤ y := by
    by_contra f
    have := (PW_strict (W := X.W)).monotone (not_le.1 f).le
    omega
  have m := (it_strict (W := X.W) k).monotone xy
  set u := it X.W k x with hu
  set v := it X.W k y with hv
  have m' : (u:ℝ) ≤ v := by exact_mod_cast m
  rcases le_or_gt H k with c | c
  · have l := hH k ((le_max_left _ _).trans c) x y hx hy hxy
    have k16 : (16:ℝ) ≤ k := H16.trans c
    set t : ℝ := k/16 with ht
    have kt : (k:ℝ) = 16*t := by rw [ht]; ring
    have t1 : 1 ≤ t := by linarith
    have l' : Real.exp (2*t) ≤ (v:ℝ)-u := by
      refine le_trans ?_ l
      rw [Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
      have c : (1:ℝ)/4 ≤ Real.log (4/3) := by
        have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num); norm_num at this ⊢; linarith
      nlinarith
    have vb : (v:ℝ) ≤ Real.exp (16*(Q+3)*t) := by
      have a : (v:ℝ) ≤ 2^k*y := by exact_mod_cast it_le k y
      have a1 : (y:ℝ) ≤ x+2 := by exact_mod_cast hy
      have a2 : (1:ℝ) ≤ 2^(Q*k) := Real.one_le_rpow (by norm_num) (by positivity)
      have a3 : (y:ℝ) ≤ 2^(Q*k+2) := by
        rw [Real.rpow_add (by norm_num)]; norm_num; linarith
      calc (v:ℝ) ≤ 2^(k:ℝ)*2^(Q*k+2) := by rw [Real.rpow_natCast]; exact a.trans (by gcongr)
        _ = Real.exp (Real.log 2*(k+(Q*k+2))) := by
          rw [← Real.rpow_add (by norm_num),Real.rpow_def_of_pos (by norm_num)]
        _ ≤ _ := by
          rw [Real.exp_le_exp]
          have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have : Real.log 2*(k+(Q*k+2)) ≤ 1*(k+(Q*k+2)) := by gcongr
          rw [kt] at this ⊢
          nlinarith
    have b := hC t t1 u v m vb
    have s := sq_exp D (show 0 < t by linarith)
    have b' : |(dd X.W u v : ℝ)| ≤ C*(1+D.factorial)*(((v:ℝ)-u)/t^D) := by
      have s' : Real.exp t ≤ D.factorial*(((v:ℝ)-u)/t^D) := s.trans (by gcongr)
      have := mul_le_mul_of_nonneg_left s' C0.le
      linarith
    calc _ ≤ C*(1+D.factorial)*(((v:ℝ)-u)/t^D)*(k:ℝ)^D := by gcongr
      _ = C*16^D*(1+D.factorial)*((v:ℝ)-u) := by rw [kt,mul_pow]; field_simp
      _ ≤ _ := by
        have : 0 ≤ H^D*((v:ℝ)-u) := mul_nonneg (by positivity) (by linarith)
        linarith
  · have a : |(dd X.W u v : ℝ)| ≤ (v:ℝ)-u := by
      have := dd_le X.W u v
      have : |(dd X.W u v : ℝ)| ≤ ((v-u : ℕ):ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub m] at this
    calc _ ≤ ((v:ℝ)-u)*H^D := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C*16^D*(1+D.factorial)*((v:ℝ)-u) := mul_nonneg (by positivity) (by linarith)
        linarith

end

end Kol.Wm
