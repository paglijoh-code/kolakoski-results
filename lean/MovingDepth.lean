import MoveTest

/-! moving-depth: matching parity histories to a depth that grows with the row. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset Filter Topology
variable {x y z n h s t i J B D : ℕ} {a a' b c ε θ K : ℝ}

/-- Eventual growth of P by a factor a' at least. -/
def Lower (a' : ℝ) := ∀ᶠ x : ℕ in atTop, a'*x ≤ P x
/-- The next padded length of an interval of length L is at most bL+c. -/
def Upper (b c : ℝ) := ∀ x z : ℕ, x ≤ z → (P z : ℝ)-P x+2 ≤ b*((z : ℝ)-x)+c

lemma u_tendsto : Tendsto Kol.u atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_add_right i 2).trans (u_ge i)) tendsto_id

/-- N_J ≥ a^J for large J. -/
lemma rows_grow (a1 : 1 < a) (aa : a < a') (L : Lower a') : ∀ᶠ J : ℕ in atTop, a^J ≤ Kol.u J := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (u_tendsto.eventually L)
  have a0 : 0 < a := by linarith
  have a0' : 0 < a' := by linarith
  have g (k : ℕ) : a'^k ≤ Kol.u (m+k) := by
    induction k with
    | zero =>
      have := u_ge m
      rw [pow_zero]; exact_mod_cast (show 1 ≤ Kol.u (m+0) by rw [Nat.add_zero]; omega)
    | succ k ih =>
      rw [← Nat.add_assoc,u_step,pow_succ']
      exact (mul_le_mul_of_nonneg_left ih a0'.le).trans (hm (m+k) (by omega))
  have t := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div a0).2 aa)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (t.eventually_ge_atTop (a^m))
  filter_upwards [eventually_ge_atTop (m+M)] with J hJ
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ J by omega)
  have := hM k (by omega)
  rw [div_pow,le_div_iff₀ (by positivity)] at this
  rw [pow_add]
  exact this.trans (g k)

/-- Padded lengths at depth t. -/
lemma pad_length (b1 : 1 < b) (U : Upper b c) (hc : c ≤ K*(b-1)) (hx : 3 ≤ x) (xz : x ≤ z)
    (t : ℕ) : ((right^[t] z-left^[t] x : ℕ) : ℝ)+K ≤ b^t*((z : ℝ)-x+K) := by
  have e (t : ℕ) : ((right^[t] z-left^[t] x : ℕ) : ℝ) = (right^[t] z : ℝ)-(left^[t] x : ℕ) :=
    Nat.cast_sub (pads_le xz t)
  induction t with
  | zero => rw [e]; simp
  | succ t ih =>
    rw [e] at ih ⊢
    have u := U _ _ (pads_le xz t)
    have l : (1 : ℕ) ≤ P (left^[t] x) := by
      have := grows hx t; have := le_P (left^[t] x); omega
    have r : ((right^[t+1] z : ℕ) : ℝ) = P (right^[t] z)+1 := by
      rw [Function.iterate_succ_apply']; unfold right; push_cast; rfl
    have q : ((left^[t+1] x : ℕ) : ℝ) = P (left^[t] x)-1 := by
      rw [Function.iterate_succ_apply']; change ((P (left^[t] x)-1 : ℕ) : ℝ) = _; rw [Nat.cast_sub l,Nat.cast_one]
    rw [r,q]
    have := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ b by linarith)
    rw [← mul_assoc,← pow_succ'] at this
    linarith

/-- J is the least index with N_J ≥ 12n. -/
def FirstRow (J n : ℕ) := 12*n ≤ Kol.u J ∧ ∀ i < J, Kol.u i < 12*n

/-- Every nonempty word of length at most exp(εs) starting at a site of row s has arbitrarily late
copies with the same first r history bits. -/
def Row (ε : ℝ) (s r : ℕ) := ∀ x z : ℕ, Kol.u s ≤ x → x < Kol.u (s+1) → x < z →
  (z : ℝ)-x ≤ Real.exp (ε*s) → ∀ M, ∃ y ≥ M, x < y ∧ At r x z y

lemma some_row (hs : Kol.u s ≤ x) : ∃ h ≥ s, Kol.u h ≤ x ∧ x < Kol.u (h+1) := by
  have ex : ∃ i, x < Kol.u i := ⟨x,by have := u_ge x; omega⟩
  classical
  have a := Nat.find_spec ex
  have b := Nat.find_min ex (m := Nat.find ex-1)
  generalize Nat.find ex = i at a b
  have i0 : s < i := by
    by_contra! q
    have := row_mono q; omega
  refine ⟨i-1,by omega,by have := b (by omega); omega,?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- From one later match in every row h ≥ s to arbitrarily late ones. -/
lemma iterate_row {r l : ℕ} (H : ∀ x, Kol.u s ≤ x → Hit r x (x+l)) (hx : Kol.u s ≤ x) (M : ℕ) :
    ∃ y ≥ M, x < y ∧ At r x (x+l) y := by
  induction M with
  | zero =>
    obtain ⟨y,p,q⟩ := H x hx
    exact ⟨y,Nat.zero_le _,p,q⟩
  | succ M ih =>
    obtain ⟨y,m,p,q⟩ := ih
    obtain ⟨w,l1,g⟩ := H y (by omega)
    refine ⟨w,by omega,by omega,q.trans ?_⟩
    rwa [Nat.add_sub_cancel_left]

/-- **The estimate at the moving height**, with free constants. -/
theorem moving (a1 : 1 < a) (aa : a < a') (L : Lower a') (b1 : 1 < b) (U : Upper b c)
    (K0 : 0 ≤ K) (hc : c ≤ K*(b-1)) (θ0 : 0 < θ) (e0 : 0 < ε) (ea : ε < Real.log a)
    (eb : ε < Real.log b)
    (slack : Real.log b-Real.log a < θ*(Real.log b-ε)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀, ∀ n ≥ n₀, (F n : ℝ) ≤ δ*(n*Real.log n) → ∀ J, FirstRow J n →
      ∀ s : ℕ, θ*J ≤ s → s ≤ J → Row ε s (J-s) := by
  have lb : 0 < Real.log b := Real.log_pos b1
  have la : 0 < Real.log a := Real.log_pos a1
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  set η := θ*(Real.log b-ε)-(Real.log b-Real.log a) with hη
  have η0 : 0 < η := by linarith
  set δ := η/(40*Real.log b) with hδ
  have δ0 : 0 < δ := by positivity
  set C := Real.log (1+K)+Real.log 48 with hC
  -- large J
  obtain ⟨J1,g1⟩ := eventually_atTop.1 (rows_grow a1 aa L)
  have t1 : Tendsto (fun s : ℕ => Real.exp ((Real.log a-ε)*s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
  obtain ⟨J2,g2⟩ := eventually_atTop.1 (t1.eventually_ge_atTop 24)
  obtain ⟨J3,g3⟩ := exists_nat_gt ((J1+J2+20 : ℕ)/θ : ℝ)
  obtain ⟨J4,g4⟩ := exists_nat_gt ((20*δ*Real.log b+C)*2/η+1)
  have n1 : ∃ n₀, ∀ n ≥ n₀, ∀ J, FirstRow J n → J1+J3+J4+1 ≤ J := by
    refine ⟨Kol.u (J1+J3+J4+1),fun n hn J hJ => ?_⟩
    by_contra! l
    have := row_mono l.le
    have := hJ.1
    have := u_ge (J1+J3+J4+1)
    omega
  obtain ⟨n₀,hn₀⟩ := n1
  refine ⟨δ,δ0,n₀+2,fun n hn hF J hJ s hs sJ => ?_⟩
  have JJ := hn₀ n (by omega) J hJ
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have Jr : (J3 : ℝ) ≤ J := by exact_mod_cast (show J3 ≤ J by omega)
  have Jr4 : (J4 : ℝ) ≤ J := by exact_mod_cast (show J4 ≤ J by omega)
  have s_big : J1+J2+20 < s := by
    rw [div_lt_iff₀ θ0] at g3
    have := mul_le_mul_of_nonneg_left Jr θ0.le
    exact_mod_cast (show ((J1+J2+20 : ℕ) : ℝ) < s by linarith)
  -- sizes
  have up : Kol.u J < 24*n := by
    have := hJ.2 (J-1) (by omega)
    have := u_double (J-1)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  have low : a^J ≤ 24*n := (g1 J (by omega)).trans (by exact_mod_cast up.le)
  have two (i : ℕ) : Kol.u i ≤ 2^(i+1) := by
    induction i with
    | zero => decide
    | succ i ih => have := u_double i; rw [pow_succ]; omega
  have ln : Real.log n ≤ J+1 := by
    have : (n : ℝ) ≤ 2^(J+1) := by
      have := two J; have := hJ.1; exact_mod_cast (show n ≤ 2^(J+1) by omega)
    have := Real.log_le_log n0 this
    rw [Real.log_pow] at this
    have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ ((J+1 : ℕ) : ℝ) by positivity)
    push_cast at *
    linarith
  -- the number of tests
  set B := 2*F n/n+1 with hB
  have many : 2*F n < B*n := by
    have := Nat.lt_div_mul_add (a := 2*F n) (show 0 < n by omega)
    rw [hB,Nat.add_mul,Nat.one_mul]; exact this
  have fewer : ((B : ℝ)-1) ≤ 2*δ*(J+1) := by
    have : ((2*F n/n : ℕ) : ℝ) ≤ ((2*F n : ℕ) : ℝ)/n := Nat.cast_div_le
    rw [hB]; push_cast at this ⊢
    have q : 2*(F n : ℝ)/n ≤ 2*(δ*Real.log n) := by
      rw [div_le_iff₀ n0]; linarith
    have := mul_le_mul_of_nonneg_left ln δ0.le
    linarith
  -- the length bound
  have size (x z : ℕ) (hx : 3 ≤ x) (xz : x ≤ z) (l : (z : ℝ)-x ≤ Real.exp (ε*s)) (i : ℕ)
      (hi : i < B) : 2*(right^[J-s+5*i] z-left^[J-s+5*i] x) < n := by
    have p := pad_length b1 U hc hx xz (J-s+5*i)
    have e1 : (1 : ℝ) ≤ Real.exp (ε*s) := Real.one_le_exp (by positivity)
    have q : (z : ℝ)-x+K ≤ Real.exp (ε*s)*(1+K) := by
      have := mul_le_mul_of_nonneg_right e1 K0; linarith
    have bt : (0 : ℝ) < b^(J-s+5*i) := by positivity
    have r := p.trans (mul_le_mul_of_nonneg_left q bt.le)
    have key : 48*(b^(J-s+5*i)*(Real.exp (ε*s)*(1+K))) < a^J := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_pow]
      have ti : ((J-s+5*i : ℕ) : ℝ) ≤ (J : ℝ)-s+10*δ*(J+1) := by
        push_cast [Nat.cast_sub sJ]
        have : (i : ℝ) ≤ (B : ℝ)-1 := by
          have : (i+1 : ℝ) ≤ B := by exact_mod_cast hi
          linarith
        linarith
      have t2 := mul_le_mul_of_nonneg_right ti lb.le
      have le : 0 < Real.log b-ε := sub_pos.2 eb
      have t3 := mul_le_mul_of_nonneg_right hs le.le
      have d1 : 10*δ*Real.log b = η/4 := by rw [hδ]; field_simp; norm_num
      have d2 : (20*δ*Real.log b+C)*2/η+1 < J := g4.trans_le Jr4
      have d3 : (20*δ*Real.log b+C)*2 < (J-1)*η := by
        rw [← div_lt_iff₀ η0]; linarith
      have d4 : (10*δ*Real.log b)*J = η/4*J := by rw [d1]
      have d5 : (10*δ*Real.log b) = η/4 := d1
      have e : (J : ℝ)*η = J*θ*(Real.log b-ε)-J*(Real.log b-Real.log a) := by rw [hη]; ring
      have pJ : 0 < (J : ℝ)*η := mul_pos (by exact_mod_cast (show 0 < J by omega)) η0
      nlinarith
    have : (48 : ℝ)*(right^[J-s+5*i] z-left^[J-s+5*i] x : ℕ) < 24*n := by linarith
    have : 48*(right^[J-s+5*i] z-left^[J-s+5*i] x) < 24*n := by exact_mod_cast this
    omega
  -- one later match from every row h ≥ s
  have one (x z : ℕ) (hx : Kol.u s ≤ x) (xz : x < z) (l : (z : ℝ)-x ≤ Real.exp (ε*s)) :
      Hit (J-s) x z := by
    obtain ⟨h,sh,h1,h2⟩ := some_row hx
    have m1 := P_extra (Kol.u (h-1))
    rw [← u_step,Nat.sub_add_cancel (by omega)] at m1
    have m2 := u_ge (h-1)
    have m3 := P_extra (Kol.u (h+1))
    rw [← u_step] at m3
    have m4 := row_mono (show h+1+1 ≤ h+3 by omega)
    have m5 := row_mono (show s ≤ h+1 by omega)
    have len : z-x+12 ≤ Kol.u s/3+1 := by
      have g := g2 s (by omega)
      have w := g1 s (by omega)
      have : Real.exp ((Real.log a-ε)*s)*Real.exp (ε*s) = a^s := by
        rw [← Real.exp_add,show (Real.log a-ε)*s+ε*s = s*Real.log a by ring,Real.exp_nat_mul,
          Real.exp_log a0]
      have f := mul_le_mul_of_nonneg_right g (Real.exp_pos (ε*s)).le
      rw [this] at f
      have : (24 : ℝ)*((z-x : ℕ) : ℝ) ≤ Kol.u s := by rw [Nat.cast_sub xz.le]; linarith
      have : 24*(z-x) ≤ Kol.u s := by exact_mod_cast this
      have big : 80 ≤ Kol.u s := by
        have := row_mono (show 20 ≤ s by omega)
        have : 80 ≤ Kol.u 20 := by
          have a := row_mono (show 12 ≤ 20 by decide)
          exact le_trans (by decide +kernel) a
        omega
      omega
    exact finite_test (by omega) sh sJ (by omega) hJ.1 (by omega) xz.le (by omega) many
      fun i hi => size x z (by have := u_ge (h-1); omega) xz.le l i hi
  intro x z x1 _ xz l M
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xz.le
  refine iterate_row (fun w hw => one w (w+d) hw (by omega) ?_) x1 M
  push_cast at l ⊢
  linarith

lemma least_exists (n : ℕ) : ∃ J, FirstRow J n := by
  have ex : ∃ i, 12*n ≤ Kol.u i := ⟨12*n,by have := u_ge (12*n); omega⟩
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i hi => by have := Nat.find_min ex hi; omega⟩

/-- The two assertions of the note: along a sequence, and for all integers. The number m is 1/θ. -/
theorem depths {m : ℕ} (m0 : 0 < m) (a1 : 1 < a) (aa : a < a') (L : Lower a') (b1 : 1 < b)
    (U : Upper b c) (K0 : 0 ≤ K) (hc : c ≤ K*(b-1)) (e0 : 0 < ε) (ea : ε < Real.log a)
    (eb : ε < Real.log b) (slack : m*(Real.log b-Real.log a) < Real.log b-ε) :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k => (F (φ k) : ℝ)/(φ k*Real.log (φ k))) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ J, FirstRow J (φ k) → ∀ s : ℕ, ⌈(J : ℝ)/m⌉₊ ≤ s → s ≤ J → Row ε s (J-s)) ∧
    (Tendsto (fun n : ℕ => (F n : ℝ)/(n*Real.log n)) atTop (𝓝 0) →
      ∀ᶠ s : ℕ in atTop, Row ε s ((m-1)*s)) := by
  have mr : (0 : ℝ) < m := Nat.cast_pos.2 m0
  obtain ⟨δ,δ0,n₀,H⟩ := moving (θ := 1/m) a1 aa L b1 U K0 hc (by positivity) e0 ea eb (by
    rw [one_div_mul_eq_div,lt_div_iff₀ mr]; linarith)
  have use {n : ℕ} (hn : 2 ≤ n) (q : (F n : ℝ)/(n*Real.log n) < δ) : (F n : ℝ) ≤ δ*(n*Real.log n) := by
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_pos (show (1 : ℝ) < n by linarith)
    exact ((div_lt_iff₀ (by positivity)).1 q).le
  constructor
  · intro φ hφ lim
    filter_upwards [lim.eventually_lt_const δ0,hφ.eventually_ge_atTop (n₀+2)] with k q hk J hJ s hs sJ
    refine H (φ k) (by omega) (use (by omega) q) J hJ s ?_ sJ
    rw [one_div_mul_eq_div]
    exact Nat.ceil_le.1 hs
  · intro lim
    obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (lim.eventually_lt_const δ0)
    filter_upwards [eventually_ge_atTop (12*(n₀+n₁+4)+40)] with s hs
    set n := Kol.u (m*s)/12 with hn
    have ms : s ≤ m*s := Nat.le_mul_of_pos_left s m0
    have big := u_ge (m*s)
    have nb : n₀+n₁+4 ≤ n := by omega
    have J : FirstRow (m*s) n := by
      refine ⟨by omega,fun i hi => ?_⟩
      have a := row_mono (show i ≤ m*s-1 by omega)
      have b := P_extra (Kol.u (m*s-1))
      rw [← u_step,Nat.sub_add_cancel (by omega)] at b
      have c := u_ge (m*s-1)
      omega
    have := H n (by omega) (use (by omega) (h₁ n (by omega))) (m*s) J s (by
      push_cast; rw [← mul_assoc,one_div_mul_cancel mr.ne',one_mul]) ms
    rwa [Nat.sub_mul,Nat.one_mul]

/-- In particular each letter of a late row returns with those bits, whatever its supply. -/
theorem site_returns {r : ℕ} (e0 : 0 < ε) (R : Row ε s r) (lo : Kol.u s ≤ x)
    (hi : x < Kol.u (s+1)) (M : ℕ) : ∃ y ≥ M, x < y ∧ At r x (x+1) y :=
  R x (x+1) lo hi (by omega) (by push_cast; have := Real.one_le_exp (show 0 ≤ ε*s by positivity)
                                 linarith) M

/-! The constants by hand: a = 13/10, b = 5/3. -/
lemma lower_hand : Lower (133/100) := by
  filter_upwards [eventually_ge_atTop 1000] with x hx
  have := P_extra x
  have : 4*x ≤ 3*P x+2 := by omega
  have : (4 : ℝ)*x ≤ 3*P x+2 := by exact_mod_cast this
  have : (1000 : ℝ) ≤ x := by exact_mod_cast hx
  linarith

lemma three_step (x : ℕ) : P (x+3) ≤ P x+5 := by
  have q := no_222 x
  rw [show x+3 = x+2+1 by omega,P_succ,show x+2 = x+1+1 by omega,P_succ,P_succ]
  revert q
  cases k x <;> cases k (x+1) <;> cases k (x+1+1) <;> simp [val]

lemma upper_hand : Upper (5/3) 3 := by
  intro x z xz
  have g : 3*(P z-P x) ≤ 5*(z-x)+2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le xz
    rw [Nat.add_sub_cancel_left]
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      by_cases s : d < 3
      · have a := P_next x
        have b := P_next (x+1)
        have m := P_mono (show x ≤ x+d by omega)
        obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
        · simp
        · omega
        · change P (x+1+1) ≤ _ at b
          rw [show x+1+1 = x+2 by omega] at b
          omega
      · have i := ih (d-3) (by omega) (by omega)
        have c := three_step (x+(d-3))
        rw [show x+(d-3)+3 = x+d by omega] at c
        have := P_mono (show x ≤ x+(d-3) by omega)
        omega
  have m := P_mono xz
  have : 3*((P z-P x : ℕ) : ℝ) ≤ 5*((z-x : ℕ) : ℝ)+2 := by exact_mod_cast g
  rw [Nat.cast_sub m,Nat.cast_sub xz] at this
  linarith

lemma e_bound : (1/250 : ℝ) < Real.log (13/10) := by
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 13/10 by norm_num)
  norm_num at this ⊢
  linarith

/-- **The version by hand**: ⌈J/2⌉ ≤ s ≤ J, and s bits in the global assertion. -/
theorem moving_hand :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k => (F (φ k) : ℝ)/(φ k*Real.log (φ k))) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ J, FirstRow J (φ k) → ∀ s : ℕ, ⌈(J : ℝ)/(2 : ℕ)⌉₊ ≤ s → s ≤ J →
        Row (1/250) s (J-s)) ∧
    (Tendsto (fun n : ℕ => (F n : ℝ)/(n*Real.log n)) atTop (𝓝 0) →
      ∀ᶠ s : ℕ in atTop, Row (1/250) s s) := by
  have := depths (m := 2) (a := 13/10) (a' := 133/100) (b := 5/3) (c := 3) (K := 5) (ε := 1/250)
    (by decide) (by norm_num) (by norm_num) lower_hand (by norm_num) upper_hand (by norm_num)
    (by norm_num) (by norm_num) e_bound
    (e_bound.trans (Real.log_lt_log (by norm_num) (by norm_num))) (by
      have s : 2*Real.log (13/10)-Real.log (5/3) = Real.log (507/500) := by
        rw [← Real.log_rpow (by norm_num),← Real.log_div (by positivity) (by norm_num)]
        norm_num
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 507/500 by norm_num)
      norm_num at this s ⊢
      linarith)
  simpa using this

#print axioms depths
#print axioms moving_hand
end Kol.Pairs
