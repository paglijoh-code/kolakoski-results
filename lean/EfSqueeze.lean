import EfFlat

/-! early-forks, Section 7: Proposition 11 (the squeeze) and Theorem 10. -/
namespace Kol.Tr
open List Function Filter Topology Kol.Hist
variable {i j l n N' q r x : ℕ} {m ε a b B : ℝ} {T : ℕ → ℕ}

/-- If 2 does not have density 1/2, some biases of rows H → ∞ tend to an m ≠ 0. -/
theorem biased_rows (ha : Blk) (nd : ¬ Mean 0) : ∃ T : ℕ → ℕ, StrictMono T ∧ ∃ m, m ≠ 0 ∧
    Tendsto (fun i => M (T i)) atTop (𝓝 m) := by
  have nt : ¬ Tendsto M atTop (𝓝 0) := fun h => nd (prefix_of ha h)
  rw [Metric.tendsto_atTop] at nt
  push Not at nt
  obtain ⟨ε,hε,h⟩ := nt
  obtain ⟨φ,mo,hφ⟩ := extraction_of_frequently_atTop (frequently_atTop.2 fun a => by
    obtain ⟨n,h1,h2⟩ := h a; exact ⟨n,h1,h2⟩)
  have cp : IsCompact (Set.Icc (-1:ℝ) 1 ∩ {x | ε ≤ |x|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨m,hm,ψ,mo',t⟩ := cp.tendsto_subseq (x := fun i => M (φ i)) fun i => by
    have := hφ i
    rw [Real.dist_eq,sub_zero] at this
    exact ⟨abs_le.1 (M_abs _),this⟩
  refine ⟨φ ∘ ψ,mo.comp mo',m,?_,t⟩
  rintro rfl
  have : ε ≤ |(0:ℝ)| := hm.2
  rw [abs_zero] at this; linarith

lemma M_ge (h : ℕ) : -(1/3) ≤ M h := by
  have a := A_four h
  have b := L_growth root_pc h
  change A (h+1) = A h*(3+M h)/2 at b
  have c := A_pos h
  rw [b] at a
  by_contra! l
  have := mul_lt_mul_of_pos_left l (show 0 < A h by linarith)
  linarith

lemma lam_two (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m)) : 4/3 ≤ (3+m)/2 ∧ (3+m)/2 ≤ 2 := by
  have a := ge_of_tendsto' hm fun i => M_ge (T i)
  have b := le_of_tendsto' hm fun i => (abs_le.1 (M_abs (T i))).2
  constructor <;> linarith

/-- P(x) is near λx. -/
lemma P_flat (hx : |(d (seg 0 x):ℝ)-m*((x:ℝ)-(0:ℕ))| ≤ ε*((x:ℝ)-(0:ℕ))) :
    |(P x:ℝ)-(3+m)/2*x| ≤ ε/2*x := by
  have p := P_dd x
  change |dd x-_| ≤ _ at hx
  rw [Nat.cast_zero,sub_zero] at hx
  rw [abs_le] at hx ⊢
  constructor <;> linarith [hx.1,hx.2]

/-- Growth of the iterates below N. -/
lemma grow_below {R V : ℝ} {W : ℕ} (hR : 1 ≤ R) (hW : (W:ℝ) ≤ V) (hP : ∀ y, W ≤ y → y ≤ N' → (P y:ℝ) ≤ R*y) (j : ℕ) :
    min (N':ℝ) (P^[j] W:ℕ) ≤ R^j*V := by
  have V0 : 0 ≤ V := (Nat.cast_nonneg W).trans hW
  induction j with
  | zero => rw [pow_zero,one_mul]; exact (min_le_right _ _).trans hW
  | succ j ih =>
    have st : R^j*V ≤ R^(j+1)*V := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left hR (show 0 ≤ R^j*V by positivity)
      linarith
    rcases le_total (P^[j] W) N' with l | l
    · rw [min_eq_right (Nat.cast_le.2 l)] at ih
      have a := hP _ (le_P_iter j W) l
      refine (min_le_right _ _).trans ?_
      rw [iterate_succ_apply',pow_succ]
      have := mul_le_mul_of_nonneg_left ih (show 0 ≤ R by linarith)
      linarith
    · rw [min_eq_left (Nat.cast_le.2 l)] at ih
      exact (min_le_left _ _).trans (ih.trans st)

/-- The lower count, from Theorem 9. -/
theorem flat_low (ha : Blk) (nm : ¬ PL.Morphic k) (hT : Tendsto T atTop atTop)
    (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m)) (m0 : m ≠ 0) {C : ℕ} (hC : 1 ≤ C) (hr : 1 ≤ r) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ i in atTop, ∀ n N' : ℕ, 3 ≤ n → 2^T i ≤ n^r → N' ≤ 2^(C*T i) → n+2 ≤ N' →
      Real.log ((N':ℝ)-n)-Real.log n-η*T i ≤ (Fr.sn n N'+1)*(Real.log ((3+m)/2)+η) := by
  obtain ⟨lam1,lam2⟩ := lam_two hm
  obtain ⟨q,hq⟩ := exists_nat_gt (2/η)
  have q0 : (0:ℝ) < q := lt_trans (by positivity) hq
  have q1 : 1 ≤ q := Nat.cast_pos.1 q0
  filter_upwards [flat ha hT hm hC hr hη,flat_free ha hT hm m0 C hr,flat_upper ha hT hm m0 C q1,
    (tendsto_natCast_atTop_atTop.comp hT).eventually_ge_atTop (2/η)] with i fl fr up T2 n N' hn big hN nN
  change 2/η ≤ (T i:ℝ) at T2
  have con : Fr.Conf n := Fr.conf_iff.2 (Fr.conflicts_iff.1 nm n)
  obtain ⟨t,-⟩ := Fr.theorem_nine hn nN con (fr n N' big hN)
  have V := up (n+1) N' (by omega) hN
  set s := Fr.sn n N'
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have R1 : 1 ≤ (3+m)/2+η := by linarith
  have wV : ((max n (Fr.pn (n+1) N'):ℕ):ℝ) ≤ 2*n*2^(T i/q) := by
    have : max n (Fr.pn (n+1) N') ≤ 2*n*2^(T i/q) := by
      refine max_le ?_ (V.trans (Nat.mul_le_mul_right _ (by omega)))
      calc n ≤ 2*n*1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    exact_mod_cast this
  have g := grow_below (N' := N') R1 wV (fun y hy hy' => by
    have ny : n ≤ y := (le_max_left _ _).trans hy
    have := P_flat (fl 0 y (Nat.zero_le y) (hy'.trans hN) (by
      rw [Nat.sub_zero]; exact big.trans (Nat.pow_le_pow_left ny r)))
    have := (abs_le.1 this).2
    have : 0 ≤ η/2*y := by positivity
    linarith) (s+1)
  have low : (N':ℝ)-n ≤ ((3+m)/2+η)^(s+1)*(2*n*2^(T i/q)) := by
    refine le_trans (le_min (by linarith) ?_) g
    have a : N'-n ≤ P^[s+1] (max n (Fr.pn (n+1) N')) :=
      t.le.trans (P_iter_mono _ (le_max_right _ _))
    rw [← Nat.cast_sub (by omega)]; exact Nat.cast_le.2 a
  have d0 : (0:ℝ) < (N':ℝ)-n := by
    have : ((n+2:ℕ):ℝ) ≤ N' := Nat.cast_le.2 nN
    push_cast at this; linarith
  have R0 : 0 < (3+m)/2+η := by linarith
  have lg := Real.log_le_log d0 low
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at lg
  have lR : Real.log ((3+m)/2+η) ≤ Real.log ((3+m)/2)+η := by
    have e : (3+m)/2+η = (3+m)/2*(1+η/((3+m)/2)) := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ (show (3+m)/2 ≠ 0 by linarith)]
    rw [e,Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1+η/((3+m)/2) by positivity)
    have : η/((3+m)/2) ≤ η := div_le_self hη.le (by linarith)
    linarith
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have l2' := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have tq : ((T i/q:ℕ):ℝ) ≤ η/2*T i := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ q0]
    rw [div_lt_iff₀ hη] at hq
    have : (0:ℝ) ≤ T i := Nat.cast_nonneg _
    nlinarith
  have t1 : 1 ≤ η/2*T i := by
    rw [div_le_iff₀ hη] at T2; linarith
  have x1 := mul_le_mul_of_nonneg_left lR (show (0:ℝ) ≤ s+1 by positivity)
  have x2 : ((T i/q:ℕ):ℝ)*Real.log 2 ≤ (T i/q:ℕ) := mul_le_of_le_one_right (Nat.cast_nonneg _) l2
  push_cast at lg
  linarith

/-- Scales: 2^{aH} ≤ n ≤ 2^{bH}. -/
def Sc (a b : ℝ) (H n : ℕ) : Prop := (2:ℝ)^(a*H) ≤ n ∧ (n:ℝ) ≤ 2^(b*H)

lemma sc_big (hT : Tendsto T atTop atTop) (h : 0 < a) (b X : ℝ) :
    ∀ᶠ i in atTop, ∀ n, Sc a b (T i) n → X ≤ n ∧ X ≤ Real.log n := by
  have t : Tendsto (fun i => (T i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [t.eventually_ge_atTop (|X|/(a*Real.log 2))] with i hi n hn
  rw [div_le_iff₀ (by positivity)] at hi
  have p : (0:ℝ) < 2^(a*(T i:ℝ)) := by positivity
  have lg := Real.log_le_log p hn.1
  rw [Real.log_rpow (by norm_num)] at lg
  have lx : X ≤ Real.log n := by linarith [le_abs_self X]
  have := Real.log_le_sub_one_of_pos (p.trans_le hn.1)
  exact ⟨by linarith,lx⟩

lemma sc_log {H : ℕ} (h : 0 < a) (hn : Sc a b H n) : (H:ℝ) ≤ 1/(a*Real.log 2)*Real.log n := by
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have lg := Real.log_le_log (by positivity) hn.1
  rw [Real.log_rpow (by norm_num)] at lg
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  linarith

lemma sc_pow {H : ℕ} (hr : 1/a ≤ r) (h : 0 < a) (hn : Sc a b H n) : 2^H ≤ n^r := by
  have p : (0:ℝ) ≤ 2^(a*(H:ℝ)) := by positivity
  have a1 := pow_le_pow_left₀ p hn.1 r
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)] at a1
  have : (2:ℝ)^(H:ℝ) ≤ 2^(a*H*r) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [div_le_iff₀ h] at hr
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) H)
    linarith
  rw [Real.rpow_natCast] at this
  have := this.trans a1
  exact_mod_cast this

/-- N = ⌊n^B⌋. -/
noncomputable def fl (B : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^B⌋₊

lemma fl_up {H C : ℕ} (hB : 0 ≤ B) (hC : b*B ≤ C) (hn : Sc a b H n) : fl B n ≤ 2^(C*H) := by
  have a1 : (fl B n:ℝ) ≤ (n:ℝ)^B := Nat.floor_le (by positivity)
  have a2 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn.2 hB
  rw [← Real.rpow_mul (by norm_num)] at a2
  have a3 : (2:ℝ)^(b*H*B) ≤ 2^((C*H:ℕ):ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) H)
    push_cast; linarith
  rw [Real.rpow_natCast] at a3
  have := a1.trans (a2.trans a3)
  exact_mod_cast this

/-- For large n, N-n ≥ n^B/2. -/
lemma fl_low (hB : 1 < B) (h4 : 4 ≤ n) (h : Real.log 4 ≤ (B-1)*Real.log n) :
    n+2 ≤ fl B n ∧ B*Real.log n-1 ≤ Real.log ((fl B n:ℝ)-n) := by
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast h4
  have n0 : (0:ℝ) < n := by linarith
  have a1 := Nat.lt_floor_add_one ((n:ℝ)^B)
  change (n:ℝ)^B < fl B n+1 at a1
  have a2 : (n:ℝ)^B = n*(n:ℝ)^(B-1) := by
    rw [← Real.rpow_one_add' n0.le (by linarith)]; congr 1; ring
  have a3 : 4 ≤ (n:ℝ)^(B-1) := by
    rw [Real.rpow_def_of_pos n0,← Real.exp_log (show (0:ℝ) < 4 by norm_num)]
    refine Real.exp_le_exp.2 ?_
    linarith
  have a4 := mul_le_mul_of_nonneg_left a3 n0.le
  have half : (n:ℝ)^B/2 ≤ (fl B n:ℝ)-n := by linarith
  refine ⟨?_,?_⟩
  · have : ((n+2:ℕ):ℝ) ≤ fl B n := by push_cast; linarith
    exact Nat.cast_le.1 this
  · have := Real.log_le_log (by positivity) half
    rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow n0] at this
    linarith [Real.log_two_lt_d9]

/-- The lower count at all lengths l between √n and n. -/
theorem low_all (ha : Blk) (nm : ¬ PL.Morphic Kol.k) (hT : Tendsto T atTop atTop)
    (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m)) (m0 : m ≠ 0) (h0 : 0 < a) (hb : 0 < b) (hB : 1 < B)
    {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ i in atTop, ∀ n, Sc a b (T i) n → ∀ l ≤ n, n ≤ l^2 →
      (B-1-γ)*Real.log n/Real.log ((3+m)/2)+1 ≤ Fr.sn l (fl B n) := by
  have ll : 0 < Real.log ((3+m)/2) := Real.log_pos (by linarith [(lam_two hm).1])
  set e := Real.log ((3+m)/2)
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  set κ := 1/(a*Real.log 2)
  have κ0 : 0 < κ := by positivity
  have B0 : 0 < B-1 := by linarith
  set η := γ/(2*(κ+(B-1)/e+1)) with hη
  have η0 : 0 < η := by positivity
  have ηs : η*(κ+(B-1)/e) ≤ γ/2 := by
    have : η*(2*(κ+(B-1)/e+1)) = γ := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨r,hr⟩ := exists_nat_ge (1/a)
  have r1 : 1 ≤ r := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hr)
  obtain ⟨C,hC⟩ := exists_nat_ge (b*B)
  have C1 : 1 ≤ C := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hC)
  filter_upwards [flat_low ha nm hT hm m0 C1 (r := 2*r) (by omega) η0,
    sc_big hT h0 b (16+Real.log 4/(B-1)+(1+2*(e+η))/(γ/2))] with i lo bg n hn l hl hl2
  obtain ⟨g1,g2⟩ := bg n hn
  have p1 : 0 ≤ Real.log 4/(B-1) := div_nonneg (Real.log_nonneg (by norm_num)) B0.le
  have p2 : 0 ≤ (1+2*(e+η))/(γ/2) := by positivity
  have n16 : 16 ≤ n := by
    have : ((16:ℕ):ℝ) ≤ n := by push_cast; linarith
    exact Nat.cast_le.1 this
  have q1 : Real.log 4 ≤ (B-1)*Real.log n := by
    have : Real.log 4/(B-1) ≤ Real.log n := by linarith
    rw [div_le_iff₀ B0] at this; linarith
  have q2 : 1+2*(e+η) ≤ γ/2*Real.log n := by
    have : (1+2*(e+η))/(γ/2) ≤ Real.log n := by linarith
    rw [div_le_iff₀ (by linarith)] at this; linarith
  obtain ⟨f1,f2⟩ := fl_low hB (by omega) q1
  have l4 : 4 ≤ l := by nlinarith
  have pw : 2^T i ≤ l^(2*r) := by
    refine (sc_pow hr h0 hn).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left hl2 r
  have w := lo l (fl B n) (by omega) pw (fl_up (by linarith) hC hn) (by omega)
  have ln : (l:ℝ) ≤ n := Nat.cast_le.2 hl
  have l0 : (0:ℝ) < l := Nat.cast_pos.2 (by omega)
  have fn : ((n+2:ℕ):ℝ) ≤ fl B n := Nat.cast_le.2 f1
  push_cast at fn
  have w1 := Real.log_le_log (show (0:ℝ) < (fl B n:ℝ)-n by linarith)
    (show (fl B n:ℝ)-n ≤ (fl B n:ℝ)-l by linarith)
  have w2 := Real.log_le_log l0 ln
  have w3 := mul_le_mul_of_nonneg_left (sc_log h0 hn) η0.le
  change η*(T i:ℝ) ≤ η*(κ*_) at w3
  set x := Real.log n
  have x0 : 0 < x := by linarith
  have big : (B-1)*x-1-η*(κ*x) ≤ (Fr.sn l (fl B n)+1)*(e+η) := by linarith
  have goal : ((B-1-γ)*x/e+1+1)*(e+η) ≤ (B-1)*x-1-η*(κ*x) := by
    have e1 : ((B-1-γ)*x/e+1+1)*(e+η) = (B-1-γ)*x+(B-1)/e*(η*x)-γ*(η*x)/e+2*(e+η) := by
      field_simp; ring
    have e2 := mul_le_mul_of_nonneg_right ηs x0.le
    have e3 : 0 ≤ γ*(η*x)/e := by positivity
    rw [e1]; linarith
  have := le_of_mul_le_mul_right (goal.trans big) (by positivity)
  linarith

lemma pn_sum (N' : ℕ) {l n : ℕ} (h : l ≤ n) {z : ℝ} (hz : ∀ j, l ≤ j → j < n → z+1 ≤ Fr.sn j N') :
    ((n:ℝ)-l)*z ≤ Fr.pn n N' := by
  induction n, h using Nat.le_induction with
  | base => rw [sub_self,zero_mul]; exact Nat.cast_nonneg _
  | succ n h ih =>
    have a := ih fun j h1 h2 => hz j h1 (by omega)
    have b := hz n h (Nat.lt_succ_self n)
    have c : ((Fr.pn n N'+Fr.sn n N':ℕ):ℝ) ≤ (Fr.pn (n+1) N'+1:ℕ) := Nat.cast_le.2 (Fr.pn_step n N')
    push_cast at c ⊢
    linarith

/-- Proposition 11, (9) and (10), for a sequence of H → ∞ along which M_H tends to m ≠ 0. -/
theorem squeeze_eleven (ha : Blk) (nm : ¬ PL.Morphic Kol.k) (hT : Tendsto T atTop atTop)
    (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m)) (m0 : m ≠ 0) (h0 : 0 < a) (hb : 0 < b) (hB : 1 < B)
    (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ n, Sc a b (T i) n →
      (B-1-ε)*Real.log n/Real.log ((3+m)/2) ≤ Fr.sn n (fl B n) ∧
      (B-1-ε)*n*Real.log n/Real.log ((3+m)/2) ≤ Fr.pn n (fl B n) ∧
      (Fr.pn n (fl B n):ℝ) ≤ (n:ℝ)^(1+ε) := by
  have ll : 0 < Real.log ((3+m)/2) := Real.log_pos (by linarith [(lam_two hm).1])
  have B0 : 0 < B-1 := by linarith
  set γ := min (ε/2) (B-1) with hγ
  have γ0 : 0 < γ := lt_min (by linarith) B0
  have γ1 : γ ≤ ε/2 := min_le_left _ _
  have γ2 : γ ≤ B-1 := min_le_right _ _
  obtain ⟨Q,hQ⟩ := exists_nat_ge (1+4*(B-1)/ε)
  have Q0 : (0:ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have Q1 : 1 ≤ Q := Nat.cast_pos.1 Q0
  obtain ⟨q,hq⟩ := exists_nat_ge (1/(a*ε))
  have q0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have q1 : 1 ≤ q := Nat.cast_pos.1 q0
  obtain ⟨C,hC⟩ := exists_nat_ge (b*B)
  filter_upwards [low_all ha nm hT hm m0 h0 hb hB γ0,flat_upper ha hT hm m0 C q1,
    sc_big hT h0 b (3+Q^2)] with i lo up bg n hn
  obtain ⟨g1,g2⟩ := bg n hn
  have nQ : 3+Q^2 ≤ n := by exact_mod_cast g1
  have x0 : 0 < Real.log n := lt_of_lt_of_le (by positivity) g2
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  refine ⟨?_,?_,?_⟩
  · have w := lo n hn n le_rfl (Nat.le_self_pow (by norm_num) n)
    have : (B-1-ε)*Real.log n/Real.log ((3+m)/2) ≤ (B-1-γ)*Real.log n/Real.log ((3+m)/2) := by
      gcongr; linarith
    linarith
  · have QQ : Q ≤ n/Q := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [← sq]; omega)
    have dv : n/Q*Q ≤ n := Nat.div_mul_le_self n Q
    have dm : n < (n/Q+1)*Q := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    have ln : n/Q+1 ≤ n := by
      by_cases o : Q = 1
      · subst o
        exfalso
        have : (1:ℝ) < (1:ℕ) := lt_of_lt_of_le (by have : 0 < 4*(B-1)/ε := by positivity
                                                   linarith) hQ
        rw [Nat.cast_one] at this; exact lt_irrefl _ this
      · have : n/Q*2 ≤ n := (Nat.mul_le_mul_left _ (by omega)).trans dv
        omega
    have w := pn_sum (fl B n) ln (z := (B-1-γ)*Real.log n/Real.log ((3+m)/2)) fun j h1 h2 =>
      lo n hn j h2.le (by
        have : (n/Q+1)*Q ≤ j*j := Nat.mul_le_mul h1 (by omega)
        rw [sq]; omega)
    refine le_trans ?_ w
    have e : (B-1-ε)*n*Real.log n/Real.log ((3+m)/2) = (n*(B-1-ε))*(Real.log n/Real.log ((3+m)/2)) := by
      ring
    rw [e,mul_div_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have dv' : ((n/Q:ℕ):ℝ)*Q ≤ n := by exact_mod_cast dv
    have QQ' : (Q:ℝ) ≤ (n/Q:ℕ) := Nat.cast_le.2 QQ
    have Q1' : (1:ℝ) ≤ Q := by exact_mod_cast Q1
    have small : (((n/Q+1:ℕ):ℝ))*(B-1) ≤ n*(ε/2) := by
      have h1 : 4*(B-1)/ε ≤ Q := by linarith
      rw [div_le_iff₀ hε] at h1
      push_cast
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (n/Q:ℕ) by positivity)
      have h3 := mul_le_mul_of_nonneg_right dv' hε.le
      have h4 := mul_le_mul_of_nonneg_right (Q1'.trans QQ') B0.le
      linarith
    have z0 : 0 ≤ ((n/Q+1:ℕ):ℝ)*γ := by positivity
    have z1 := mul_le_mul_of_nonneg_left γ1 n0.le
    linarith
  · have w := up n (fl B n) (by omega) (fl_up (by linarith) hC hn)
    have w' : (Fr.pn n (fl B n):ℝ) ≤ n*2^(T i/q) := by exact_mod_cast w
    refine w'.trans ?_
    rw [Real.rpow_add n0,Real.rpow_one]
    refine mul_le_mul_of_nonneg_left ?_ n0.le
    have r1 := Real.rpow_le_rpow (by positivity) hn.1 hε.le
    rw [← Real.rpow_mul (by norm_num)] at r1
    refine le_trans ?_ r1
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_div_le.trans ?_)
    rw [div_le_iff₀ q0]
    rw [div_le_iff₀ (by positivity)] at hq
    have := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (T i))
    linarith

/-- Proposition 11, no conflict of length n in K₁…K_N. -/
theorem squeeze_free (ha : Blk) (hT : Tendsto T atTop atTop) (hm : Tendsto (fun i => M (T i)) atTop (𝓝 m))
    (m0 : m ≠ 0) (h0 : 0 < a) (hB : 0 ≤ B) : ∀ᶠ i in atTop, ∀ n, Sc a b (T i) n → Fr.Free n (fl B n) := by
  obtain ⟨r,hr⟩ := exists_nat_ge (1/a)
  have r1 : 1 ≤ r := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hr)
  obtain ⟨C,hC⟩ := exists_nat_ge (b*B)
  filter_upwards [flat_free ha hT hm m0 C r1] with i fr n hn
  exact fr n _ (sc_pow hr h0 hn) (fl_up hB hC hn)

/-- Theorem 10. -/
theorem theorem_ten (ha : Blk) (nm : ¬ PL.Morphic Kol.k) {C B Λ δ : ℝ} (hC : 0 < C) (hB : 1 < B) (hΛ : 1 < Λ)
    (hδ : 0 < δ) {ν : ℕ → ℕ} (mo : StrictMono ν) (hL : ∀ j, Real.log (ν (j+1)) ≤ Λ*Real.log (ν j))
    (h : ∀ j, (Fr.bn (ν j):ℝ) ≤ C*Real.log (ν j) ∨ (Fr.pT (ν j):ℝ) ≤ C*ν j*Real.log (ν j) ∨
      (ν j:ℝ)^(1+δ) ≤ Fr.pn (ν j) ⌊(ν j:ℝ)^B⌋₊) : Mean 0 := by
  by_contra nd
  obtain ⟨T,mT,m,m0,hm⟩ := biased_rows ha nd
  have hT := mT.tendsto_atTop
  have ll : 0 < Real.log ((3+m)/2) := Real.log_pos (by linarith [(lam_two hm).1])
  set e := Real.log ((3+m)/2)
  have Λ0 : 0 < Λ := by linarith
  obtain ⟨c,hc⟩ := exists_nat_ge (C*Λ)
  obtain ⟨c',hc'⟩ := exists_nat_ge Λ
  have p2 : Tendsto (fun i => 2^T i) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hT
  obtain ⟨i,s1,s2,fr,bg,h0,T1⟩ := ((squeeze_eleven (a := 1) (b := Λ) ha nm hT hm m0 one_pos Λ0
      (show 1 < C*e+3 by have := mul_pos hC ll; linarith) one_pos).and
    ((squeeze_eleven (a := 1) (b := Λ) ha nm hT hm m0 one_pos Λ0 hB (half_pos hδ)).and
    ((flat_free ha hT hm m0 (c+5*c'+13) le_rfl).and ((sc_big hT one_pos Λ 4).and
    ((p2.eventually_gt_atTop (ν 0)).and (hT.eventually_ge_atTop 1)))))).exists
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have l2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨j,j1,j2⟩ : ∃ j, 2^T i ≤ ν j ∧ Real.log (ν j) ≤ Λ*(T i*Real.log 2) := by
    classical
    have ex : ∃ j, 2^T i ≤ ν j := ⟨2^T i,mo.le_apply⟩
    have g := Nat.find_spec ex
    have g' := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
    generalize Nat.find ex = j at g g'
    obtain _ | j := j
    · omega
    refine ⟨j+1,g,(hL j).trans (mul_le_mul_of_nonneg_left ?_ Λ0.le)⟩
    have lt := not_le.1 (g' j (Nat.lt_succ_self j))
    rcases Nat.eq_zero_or_pos (ν j) with z | z
    · rw [z,Nat.cast_zero,Real.log_zero]; positivity
    · rw [← Real.log_pow]
      refine Real.log_le_log (Nat.cast_pos.2 z) ?_
      exact_mod_cast lt.le
  have H := h j
  generalize ν j = n at j1 j2 H
  have n0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) j1
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  have sc : Sc 1 Λ (T i) n := by
    refine ⟨?_,?_⟩
    · rw [one_mul,Real.rpow_natCast]; exact_mod_cast j1
    · rw [← Real.log_le_log_iff n0' (by positivity),Real.log_rpow (by norm_num)]
      linarith
  obtain ⟨g1,g2⟩ := bg n sc
  have n4 : 4 ≤ n := by exact_mod_cast g1
  have x0 : 0 < Real.log n := by linarith
  rcases H with H | H | H
  · obtain ⟨l,hl⟩ := ENat.ne_top_iff_exists.1 (Fr.conflicts_iff.1 nm n)
    have five := Fr.nine_five (n := n) (by omega) hl.symm
    have bb : Fr.bn n ≤ c*T i := by
      have t0 : (0:ℝ) ≤ T i := Nat.cast_nonneg _
      have a1 := mul_le_mul_of_nonneg_left j2 hC.le
      have a2 := mul_le_mul_of_nonneg_right hc t0
      have a3 : C*Λ*(T i*Real.log 2) ≤ C*Λ*T i :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right t0 l2') (by positivity)
      have : (Fr.bn n:ℝ) ≤ (c*T i:ℕ) := by push_cast; linarith
      exact Nat.cast_le.1 this
    have nn : n ≤ 2^(c'*T i) := by
      have a1 : (2:ℝ)^(Λ*T i) ≤ 2^((c'*T i:ℕ):ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; exact mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
      rw [Real.rpow_natCast] at a1
      have := sc.2.trans a1
      exact_mod_cast this
    have up : l ≤ 2^((c+5*c'+13)*T i) := by
      set Y := 2^(c'*T i) with hY
      have Y1 : 1 ≤ Y := Nat.one_le_two_pow
      have a1 : 2^(Fr.bn n+1) ≤ 2^(c*T i+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a2 : (n+1)^5 ≤ (2*Y)^5 := Nat.pow_le_pow_left (by omega) 5
      have a3 := Nat.mul_le_mul a1 (Nat.mul_le_mul_left 64 a2)
      have a4 : 2^(c*T i+1)*(64*(2*Y)^5) = 2^(c*T i+5*(c'*T i)+12) := by
        rw [hY]; ring
      have a5 : Y+1 ≤ 2^(c*T i+5*(c'*T i)+12) := by
        calc Y+1 ≤ 2^(c'*T i+1) := by rw [pow_succ]; omega
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have a6 : 2^(c*T i+5*(c'*T i)+13) = 2*2^(c*T i+5*(c'*T i)+12) := by rw [pow_succ]; ring
      calc l ≤ 2^(c*T i+5*(c'*T i)+13) := by omega
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          have : (c+5*c'+13)*T i = c*T i+5*(c'*T i)+13*T i := by ring
          omega)
    obtain ⟨x,y,hx,hy,w,ne⟩ := Fr.least_mem hl.symm
    exact ne (fr n l (by rwa [pow_one]) up x y hx hy w)
  · have w := (s1 n sc).2.1
    have w' : (Fr.pn n (fl (C*e+3) n):ℝ) ≤ Fr.pT n := Nat.cast_le.2 (Fr.pn_le_pT _ _)
    have q : (C*e+3-1-1)*n*Real.log n/e = C*n*Real.log n+n*Real.log n/e := by field_simp; ring
    rw [q] at w
    have : 0 < n*Real.log n/e := by positivity
    linarith
  · have w := (s2 n sc).2.2
    have n1 : (1:ℝ) < n := by linarith
    have := Real.rpow_lt_rpow_of_exponent_lt n1 (show 1+δ/2 < 1+δ by linarith)
    change _ ≤ (Fr.pn n (fl B n):ℝ) at H
    linarith
end Kol.Tr
