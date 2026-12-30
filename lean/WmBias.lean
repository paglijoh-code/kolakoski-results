import WmBal

/-!
# structure/self-reading-model, 4.4: Theorem 1 (d) and Lemma 3
-/

namespace Kol.Wm
open Finset

variable {D j1 : ℕ} {X : St}

lemma nB_sum (X : St) (a n : ℕ) [DecidablePred X.B] : nB X a (a+n) = #{z ∈ range n | X.B (a+z)} := by
  classical
  unfold nB
  rw [card_filter,card_filter,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  exact sum_congr rfl fun i _ => by congr

section
variable (h : Full (par D j1) X)
include h

lemma Full.nB_sparse : ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ x y : ℕ, 384 ≤ x → x ≤ y → Real.exp t ≤ x →
    (nB X x y : ℝ)*(c*t^D) ≤ (y-x)+c*t^D := by
  classical
  obtain ⟨c,c0,hc⟩ := h.gap
  refine ⟨c,c0,fun t t0 x y hx l ht => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rcases (show 0 ≤ c*t^D by positivity).eq_or_lt with e | e
  · rw [← e]; push_cast; simp
  rw [nB_sum]
  have := sparse e (S := {z ∈ range n | X.B (x+z)}) (N := n) (fun b hb => mem_range.1 (mem_filter.1 hb).1) ?_
  · push_cast; linarith
  intro b hb b' hb' l
  obtain ⟨-,hb⟩ := mem_filter.1 hb
  obtain ⟨-,hb'⟩ := mem_filter.1 hb'
  obtain ⟨d,d',k,k1,k2,k3,k4⟩ := exists_nx hb hb' le_rfl (show x+b < x+b' by omega)
  obtain rfl : d = x+b := by omega
  have g := hc _ d' k (by omega)
  have x1 : (d':ℝ) ≤ x+b' := by exact_mod_cast k4
  have x2 : t ≤ Real.log ((x+b : ℕ):ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < x+b))]
    exact ht.trans (by exact_mod_cast (by omega : x ≤ x+b))
  have x3 : c*t^D ≤ c*Real.log ((x+b : ℕ):ℝ)^D := by gcongr
  have x4 : ((x+b : ℕ):ℝ) = x+b := by push_cast; rfl
  linarith

/-- The balance between two places x ≤ y ≤ exp(Qt), up to exp(t) letters. -/
theorem Full.balance (Q : ℝ) (Q0 : 0 < Q) : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ x y : ℕ, x ≤ y → (y:ℝ) ≤ Real.exp (Q*t) →
    |(dd X.W x y : ℝ)| ≤ C*((y-x)/t^D+Real.exp t) := by
  obtain ⟨c,c0,hc⟩ := h.nB_sparse
  have m384 : 384 ≤ it X.W 2 384 := le_it _ _
  have f5 := @Full.five' _ _ h
  generalize it X.W 2 384 = M0 at m384 f5
  set K := 7*((par D j1).E+1)+41 with hK
  refine ⟨377/c+(M0+2)+377+1520*((4*Q+2)^K*(K.factorial:ℝ)),by positivity,fun t t1 x y l hy => ?_⟩
  have t0 : 0 < t := by linarith
  have e1 : 1 ≤ Real.exp t := Real.one_le_exp t0.le
  have base : ∀ a b : ℕ, |(dd X.W a b : ℝ)| ≤ (b-a : ℕ) := fun a b => by
    have := dd_le X.W a b
    exact_mod_cast this
  set u := M0+⌈Real.exp t⌉₊ with hu
  have hu2 : (u:ℝ) ≤ (M0+2)*Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    rw [hu]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M0]
  have hu3 : Real.exp t ≤ u := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈Real.exp t⌉₊ ≤ u)
  have P1 : 0 ≤ (y-x : ℝ)/t^D := div_nonneg (sub_nonneg.2 (by exact_mod_cast l)) (by positivity)
  set F : ℝ := (4*Q+2)^K*(K.factorial:ℝ) with hF
  have F0 : 0 ≤ F := by positivity
  have M00 : (0:ℝ) ≤ M0 := Nat.cast_nonneg _
  have c1 : 0 < 377/c := by positivity
  set a := max x u with ha
  rcases Nat.lt_or_ge y a with q | q
  · have q1 : y ≤ u := by omega
    calc _ ≤ ((y-x : ℕ):ℝ) := base x y
      _ ≤ u := by exact_mod_cast (by omega : y-x ≤ u)
      _ ≤ (M0+2)*Real.exp t := hu2
      _ ≤ _ := by
        have : 0 ≤ (377/c+(M0+2)+377+1520*F)*((y-x : ℝ)/t^D) := by positivity
        have : 0 ≤ (377/c+377+1520*F)*Real.exp t := by positivity
        nlinarith
  · have xa : x ≤ a := le_max_left _ _
    have ua : u ≤ a := le_max_right _ _
    have hy0 : (0:ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    obtain ⟨m,m1,m2⟩ := h.lev' y (by omega)
    have f := f5 (m := m) (x := a) (y := y) (by omega) q m2
    have f' : |(dd X.W a y : ℝ)| ≤ 377*nB X a y+1520*((m:ℝ)+2)^K := by exact_mod_cast f
    have ml : (m:ℝ) ≤ 4*(Q*t) := by
      refine (h.lev_log m1).trans ?_
      gcongr
      rwa [Real.log_le_iff_le_exp hy0]
    have pl : ((m:ℝ)+2)^K ≤ F*Real.exp t := by
      calc _ ≤ ((4*Q+2)*t)^K := by gcongr; nlinarith
        _ = (4*Q+2)^K*t^K := mul_pow _ _ _
        _ ≤ (4*Q+2)^K*(K.factorial*Real.exp t) := by
          gcongr
          have := Real.pow_div_factorial_le_exp t t0.le K
          rwa [div_le_iff₀ (by positivity),mul_comm] at this
        _ = _ := by rw [hF]; ring
    have s := hc t t0.le a y (by omega) q (hu3.trans (by exact_mod_cast ua))
    have p : 0 < c*t^D := by positivity
    have s' : (nB X a y : ℝ) ≤ (y-x)/t^D/c+1 := by
      have : (nB X a y : ℝ) ≤ ((y-a)+c*t^D)/(c*t^D) := by rwa [le_div_iff₀ p]
      refine this.trans ?_
      rw [add_div,div_self p.ne',div_div,mul_comm (t^D) c]
      gcongr
    have z : (dd X.W x y : ℝ) = dd X.W x a+dd X.W a y := by exact_mod_cast dd_add X.W xa q
    have b0 : |(dd X.W x a : ℝ)| ≤ (M0+2)*Real.exp t := by
      refine (base x a).trans (le_trans ?_ hu2)
      exact_mod_cast (by omega : a-x ≤ u)
    rw [z]
    refine (abs_add_le _ _).trans ?_
    set R := (y-x : ℝ)/t^D with hR
    have : 377*(R/c+1) = 377/c*R+377 := by ring
    have : 0 ≤ ((M0+2)+377+1520*F)*R := by positivity
    have : 0 ≤ (377/c)*Real.exp t := by positivity
    nlinarith

omit h in
lemma sq_exp (D : ℕ) {t : ℝ} (ht : 0 < t) : Real.exp t ≤ D.factorial*(Real.exp (2*t)/t^D) := by
  have := Real.pow_div_factorial_le_exp t ht.le D
  rw [div_le_iff₀ (by positivity)] at this
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),two_mul,Real.exp_add]
  nlinarith [Real.exp_pos t]

/-- Theorem 1 (d), first part: the prefix of length N has the bias O(1/(log N)^D). -/
theorem Full.bias : ∃ C > 0, ∀ N : ℕ, 2 ≤ N → (|(d (ws X.W 0 N) : ℝ)|)*Real.log N^D ≤ C*N := by
  obtain ⟨C,C0,hC⟩ := h.balance 2 (by norm_num)
  refine ⟨C*2^D*(1+D.factorial)+2^D,by positivity,fun N hN => ?_⟩
  have N1 : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have L0 := Real.log_pos N1
  have e : dd X.W 0 N = d (ws X.W 0 N) := by unfold dd; rw [Nat.sub_zero]
  set L := Real.log N with hL
  rcases le_total 2 L with q | q
  · have a := hC (L/2) (by linarith) 0 N (Nat.zero_le _) (by
      rw [show 2*(L/2) = L by ring,hL,Real.exp_log (by linarith)])
    have b := sq_exp D (show 0 < L/2 by linarith)
    rw [show 2*(L/2) = L by ring,hL,Real.exp_log (by linarith),← hL] at b
    rw [e] at a
    push_cast at a
    rw [sub_zero] at a
    have c : |(d (ws X.W 0 N) : ℝ)| ≤ C*(1+D.factorial)*(N/(L/2)^D) := by
      refine a.trans ?_
      have := mul_le_mul_of_nonneg_left b C0.le
      linarith
    calc _ ≤ C*(1+D.factorial)*(N/(L/2)^D)*L^D := by gcongr
      _ = C*2^D*(1+D.factorial)*N := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr; linarith [pow_pos (show (0:ℝ) < 2 by norm_num) D]
  · have a := dd_le X.W 0 N
    rw [e] at a
    have a' : |(d (ws X.W 0 N) : ℝ)| ≤ N := by exact_mod_cast a
    calc _ ≤ (N:ℝ)*2^D := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C*2^D*(1+D.factorial)*N := by positivity
        linarith

end

/-! ### Lemma 3 -/

section
variable {p : Par} (h : Full p X)
include h

/-- Every cut becomes captured, or it is one of the fixed cuts 0 and 1. -/
lemma Full.capt_all {x j i : ℕ} (hx : x < A X.W (j+1)) (hi : tc p (j+258)+256 ≤ i) :
    x < 2 ∨ 256 ≤ it X.W i x ∧ Cpt X.B (it X.W i x) := by
  have hb := (h.pre 0).1
  rcases Nat.lt_or_ge x 2 with c | c
  · exact Or.inl c
  refine Or.inr ?_
  obtain ⟨w,hw⟩ : ∃ w, w = 256 := ⟨_,rfl⟩
  rw [← hw] at hi
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  have g := it_grow hb c w
  obtain ⟨l,a,b⟩ := h.lev' (it X.W w x) (by omega)
  have hl : l ≤ j+258 := by
    by_contra f
    have a1 := A_mono X.W (show j+1+w ≤ l by omega)
    have a2 := it_strict (W := X.W) w hx
    have a3 : A X.W (j+1+w) = it X.W w (A X.W (j+1)) := by rw [add_comm]; exact A_add _ _ _
    omega
  have t : tc p l ≤ tc p (j+258) := by
    unfold tc
    have : Nat.clog 2 (l+7) ≤ Nat.clog 2 (j+258+7) := Nat.clog_mono_right 2 (by omega)
    gcongr
  have e : ∀ v, it X.W (v+w) x = it X.W v (it X.W w x) := fun v => it_add _ _ _
  rw [show tc p (j+258)+w+u = (tc p (j+258)+u)+w by omega,e]
  exact ⟨((A_ge _ _).trans a).trans (le_it _ _),h.capt a b (by omega)⟩

/-- Lemma 3 (separation), with the time τ of capture. -/
theorem Full.separate {x y j τ : ℕ} (hy : y < A X.W (j+1)) (hxy : PW X.W x+2 ≤ PW X.W y)
    (ht : τ = tc p (j+258)+256) (k : ℕ) : 125*(4:ℝ)^k ≤ 3^k*(it X.W (k+τ) y-it X.W (k+τ) x) := by
  have hb := (h.pre 0).1
  have l : x < y := by
    by_contra f
    have := PW_strict.monotone (f := PW X.W) (not_lt.1 f)
    omega
  have τ1 : 1 ≤ τ := by omega
  have d1 : it X.W τ x+2 ≤ it X.W τ y := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' τ1
    rw [it_succ',it_succ']
    have := (it_dist (W := X.W) (show PW X.W x ≤ PW X.W y by omega) r).1
    have := (it_strict (W := X.W) r).monotone (show PW X.W x ≤ PW X.W y by omega)
    omega
  have key : it X.W τ x+(2+125) ≤ it X.W τ y := by
    have cx := h.capt_all (l.trans hy) ht.ge
    have cy := h.capt_all hy ht.ge
    have y2 : 2 ≤ y := by
      by_contra f
      obtain rfl : x = 0 := by omega
      obtain rfl : y = 1 := by omega
      have a := (it_01 hb 1).1; have b := (it_01 hb 1).2
      change PW X.W 0 = 0 at a; change PW X.W 1 = 1 at b
      omega
    rcases cy with c | ⟨c0,c⟩
    · omega
    rcases cx with c' | ⟨c0',c'⟩
    · have : it X.W τ x ≤ 1 := by
        obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
        · rw [(it_01 hb _).1]; omega
        · rw [(it_01 hb _).2]
      omega
    · have sep : ∀ b b', X.B b → X.B b' → 255 ≤ b → b < b' → b+128 ≤ b' := by
        intro b b' hb1 hb2 h0 hl
        have h0 : 256 ≤ b := by
          by_contra f
          have := h.even hb1
          obtain rfl : b = 255 := by omega
          exact absurd this (by decide)
        obtain ⟨j,j1,j2⟩ := h.lev' b h0
        obtain ⟨d,d',k,k1,k2,k3,k4⟩ := exists_nx hb1 hb2 le_rfl hl
        obtain rfl : d = b := by omega
        have hb' : d' ≤ A X.W (j+1) := by
          by_contra f
          exact k.2.2.2 _ j2 (by omega) ((h.pre j).bA le_rfl)
        have := ((h.pre j).size le_rfl k j1 hb').1
        have := mm_ge (p := p) (rd p j)
        omega
      rcases c with c | ⟨b,c,e⟩ <;> rcases c' with c' | ⟨b',c',e'⟩
      · have := sep _ _ c' c (by omega) (by omega); omega
      · have := sep _ _ c' c (by omega) (by omega); omega
      · have := sep _ _ c' c (by omega) (by omega); omega
      · have := sep _ _ c' c (by omega) (by omega); omega
  obtain ⟨n,hn⟩ : ∃ n, ∀ i < k, it X.W i (it X.W τ y) ≤ A X.W (n+1) := by
    refine ⟨it X.W k (it X.W τ y),fun i hi => ?_⟩
    have a := h.big (it X.W k (it X.W τ y))
    have := it_mono_left (W := X.W) hi.le (it X.W τ y)
    omega
  have g := grow_it (h.pre n).noTr key k hn
  rw [it_add,it_add]
  have m := (it_strict (W := X.W) k).monotone (show it X.W τ x ≤ it X.W τ y by omega)
  have g' : (3:ℝ)^k*2+4^k*125 ≤ 3^k*((it X.W k (it X.W τ y)-it X.W k (it X.W τ x) : ℕ):ℝ) := by exact_mod_cast g
  rw [Nat.cast_sub m] at g'
  have : (0:ℝ) < 3^k := by positivity
  linarith

end

end Kol.Wm
