import BcMain

/-!
# structure/balanced-columns: Corollary 3

Public note `results/structure/balanced-columns/NOTE.md`, Section 1.3. If the walk over every block
of K is bounded by F of its length, with F(M)/M → 0, then v grows fast.

* `cor_three`: the bound (8);
* `cor_three_a`, `cor_three_a_sum`: part (a) and the order n^(2-s) of v;
* `cor_three_b`, `cor_three_b_sum`: part (b) and the order n²/log n of v.
-/

namespace Kol.Bc
open Finset Filter Topology
open Kol.Strips Kol.OM
open Kol.FS (UFreq)

/-- The hypotheses of Corollary 3 on F. -/
structure WalkBound (F : ℝ → ℝ) : Prop where
  mono : ∀ x y, 1 ≤ x → x ≤ y → F x ≤ F y
  one : ∀ x, 1 ≤ x → 1 ≤ F x
  small : Tendsto (fun M => F M/M) atTop (𝓝 0)
  walk : ∀ a n : ℕ, 1 ≤ n → |(d (seg a (a+n)) : ℝ)| ≤ F n

variable {F : ℝ → ℝ}

/-- A small walk gives the uniform frequency 1/2. -/
lemma WalkBound.freq (w : WalkBound F) : UFreq (1/2) := by
  intro r r0
  have t := (w.small.comp tendsto_natCast_atTop_atTop).eventually_lt_const r0
  obtain ⟨N,hN⟩ := eventually_atTop.mp t
  refine ⟨max N 1,fun n hn a => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have b := hN n ((le_max_left _ _).trans hn)
  have c := w.walk a n n1
  have e := BD.d_eq (seg a (a+n))
  rw [length_seg,Nat.add_sub_cancel_left] at e
  have e' : (d (seg a (a+n)) : ℝ) = 2*((seg a (a+n)).count true : ℝ)-n := by exact_mod_cast e
  simp only [Function.comp_apply,div_lt_iff₀ n0] at b
  have g : ((seg a (a+n)).count true : ℝ)/n-1/2 = (d (seg a (a+n)) : ℝ)/(2*n) := by
    rw [e']; field_simp
  rw [g,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2*n),div_le_iff₀ (by positivity)]
  nlinarith

/-- The bound with any common bound L for the lengths of the tiles. -/
lemma walk_core (w : WalkBound F) {k : ℕ} {L : ℝ} (L1 : 1 ≤ L)
    (hL : ∀ x, ∀ j < k, ((P^[j] (x+1)-P^[j] x : ℕ) : ℝ) ≤ L) :
    (k : ℝ) ≤ (branches k).card*Real.logb 2 (6*(branches k).card^2*(1+F L)) := by
  refine prop_four_K w.freq (fun _ => branches_length) (forks_runs (condI_of w.freq) k)
    (zero_le_one.trans (w.one L L1)) fun x _ j hj => ?_
  have s : P^[j] x < P^[j] (x+1) := RO.P_strictMono.iterate j (Nat.lt_succ_self x)
  have c := w.walk (P^[j] x) (P^[j] (x+1)-P^[j] x) (by omega)
  rw [Nat.add_sub_cancel' s.le] at c
  exact c.trans (w.mono _ _ (by exact_mod_cast (show 1 ≤ P^[j] (x+1)-P^[j] x by omega)) (hL x j hj))

/-- **Corollary 3, the bound (8).** -/
theorem cor_three (w : WalkBound F) (k : ℕ) :
    (k : ℝ) ≤ (branches k).card*
      Real.logb 2 (6*(branches k).card^2*(1+F (2*(5/3)^k))) := by
  have o : ∀ j : ℕ, (1 : ℝ) ≤ (5/3)^j := fun j => one_le_pow₀ (by norm_num)
  refine walk_core w (by linarith [o k]) fun x j hj => ?_
  have a := len_le j x
  have b : (5/3 : ℝ)^j ≤ (5/3)^k := pow_le_pow_right₀ (by norm_num) hj.le
  linarith

/-- Solving the bound for the number of forks. -/
lemma beat {f : ℕ} {κ φ G : ℝ} (k0 : 0 < κ) (G1 : 1 ≤ G) (φ1 : 1 ≤ φ)
    (h : κ ≤ f*Real.logb 2 (6*f^2*(1+G)))
    (hφ : φ*(Real.logb 2 12+2*Real.logb 2 φ+Real.logb 2 G) < κ) : φ ≤ f := by
  by_contra! c
  rcases Nat.eq_zero_or_pos f with rfl | f0
  · simp only [Nat.cast_zero,zero_mul] at h; linarith
  have f1 : (1 : ℝ) ≤ f := by exact_mod_cast f0
  have G0 : 0 < G := by linarith
  have p0 : 0 < φ := by linarith
  have e : Real.logb 2 (12*φ^2*G) = Real.logb 2 12+2*Real.logb 2 φ+Real.logb 2 G := by
    rw [Real.logb_mul (by positivity) G0.ne',Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow]
    push_cast; ring
  have m : 6*(f : ℝ)^2*(1+G) ≤ 12*φ^2*G := by
    have : (f : ℝ)^2 ≤ φ^2 := pow_le_pow_left₀ (by linarith) c.le 2
    calc 6*(f : ℝ)^2*(1+G) ≤ 6*φ^2*(1+G) := by gcongr
      _ ≤ 6*φ^2*(2*G) := by gcongr; linarith
      _ = _ := by ring
  have l := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) m
  have z : 0 ≤ Real.logb 2 (12*φ^2*G) := Real.logb_nonneg (by norm_num) (by
    have : 1 ≤ φ^2 := one_le_pow₀ φ1
    nlinarith)
  rw [← e] at hφ
  have q : (f : ℝ)*Real.logb 2 (6*f^2*(1+G)) ≤ φ*Real.logb 2 (12*φ^2*G) :=
    (mul_le_mul_of_nonneg_left l (by linarith)).trans (mul_le_mul_of_nonneg_right c.le z)
  linarith

/-- The bound with lengths B·(3/2+ε)^k. -/
lemma walk_freq (w : WalkBound F) {ε : ℝ} (e0 : 0 < ε) : ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ,
    1 ≤ B*(3/2+ε)^k ∧ (k : ℝ) ≤ (branches k).card*
      Real.logb 2 (6*(branches k).card^2*(1+F (B*(3/2+ε)^k))) := by
  obtain ⟨B,B1,hB⟩ := len_freq w.freq e0
  refine ⟨B,B1,fun k => ?_⟩
  have o : (1 : ℝ) ≤ (3/2+ε)^k := one_le_pow₀ (by linarith)
  have L1 : 1 ≤ B*(3/2+ε)^k := one_le_mul_of_one_le_of_one_le B1 o
  refine ⟨L1,walk_core w L1 fun x j hj => (hB j x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hj.le) (by linarith)

lemma log_len {B q : ℝ} (B1 : 1 ≤ B) (q1 : 1 < q) (k : ℕ) :
    Real.logb 2 (B*q^k) = Real.logb 2 B+k*Real.logb 2 q := by
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow]

lemma len_top {B q : ℝ} (B1 : 1 ≤ B) (q1 : 1 < q) :
    Tendsto (fun k : ℕ => B*q^k) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt q1).const_mul_atTop (by linarith)

lemma lg_top : Tendsto (fun k : ℕ => Real.logb 2 k) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

lemma lg_small {s : ℝ} (s0 : 0 < s) :
    Tendsto (fun k : ℕ => Real.logb 2 k/(k : ℝ)^s) atTop (𝓝 0) := by
  have a := (isLittleO_log_rpow_atTop s0).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have b := a.div_const (Real.log 2)
  rw [zero_div] at b
  refine b.congr fun k => ?_
  simp only [Function.comp_apply,Real.logb]
  ring

lemma mean_top {b q : ℝ} : Tendsto (fun k : ℕ => b/k+q) atTop (𝓝 q) := by
  simpa using (tendsto_const_div_atTop_nhds_zero_nat b).add_const q

/-- **Corollary 3(a)**: liminf f_k/k^(1-s) ≥ 1/(C·(log(3/2))^s). -/
theorem cor_three_a (w : WalkBound F) {C s : ℝ} (C0 : 0 < C) (s0 : 0 < s) (s1 : s < 1)
    (hF : ∀ᶠ M in atTop, Real.logb 2 (F M) ≤ C*(Real.logb 2 M)^s) {c : ℝ}
    (hc : c < 1/(C*(Real.logb 2 (3/2))^s)) :
    ∀ᶠ k : ℕ in atTop, c*(k : ℝ)^(1-s) ≤ (count (k+1) : ℝ)-count k := by
  rcases le_or_gt c 0 with c0 | c0
  · refine Eventually.of_forall fun k => ?_
    rw [count_real]
    exact (mul_nonpos_of_nonpos_of_nonneg c0 (by positivity)).trans (Nat.cast_nonneg _)
  have l0 := Real.logb_pos (b := 2) (by norm_num) (show (1 : ℝ) < 3/2 by norm_num)
  have ct : ContinuousAt (fun ε : ℝ => c*(C*(Real.logb 2 (3/2+ε))^s)) 0 := by
    have a1 : ContinuousAt (fun ε : ℝ => Real.logb 2 (3/2+ε)) 0 :=
      (Real.continuousAt_logb (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    exact continuousAt_const.mul (continuousAt_const.mul (a1.rpow_const (Or.inr s0.le)))
  have v0 : c*(C*(Real.logb 2 (3/2+0))^s) < 1 := by
    rw [add_zero]; rwa [lt_div_iff₀ (by positivity)] at hc
  obtain ⟨δ,d0,hd⟩ := Metric.eventually_nhds_iff.mp (ct.eventually_lt_const v0)
  have g := hd (y := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  have q1 : 1 < 3/2+δ/2 := by linarith
  obtain ⟨B,B1,hB⟩ := walk_freq w (ε := δ/2) (by positivity)
  generalize 3/2+δ/2 = q at *
  have lq : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) q1
  have lB : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) B1
  have T : Tendsto (fun k : ℕ => c*((Real.logb 2 12+2*Real.logb 2 c)/(k : ℝ)^s
      +2*(1-s)*(Real.logb 2 k/(k : ℝ)^s)+C*(Real.logb 2 B/k+Real.logb 2 q)^s)) atTop
      (𝓝 (c*(0+2*(1-s)*0+C*(Real.logb 2 q)^s))) := by
    refine Tendsto.const_mul _ (Tendsto.add (Tendsto.add ?_ ((lg_small s0).const_mul _))
      (Tendsto.const_mul _ (mean_top.rpow_const (Or.inr s0.le))))
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop s0).comp tendsto_natCast_atTop_atTop)
  have g' : c*(0+2*(1-s)*0+C*(Real.logb 2 q)^s) < 1 := by
    rw [mul_zero,add_zero,zero_add]; exact g
  have T1 := T.eventually_lt_const g'
  have big := (((tendsto_rpow_atTop (show 0 < 1-s by linarith)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop c0).eventually_ge_atTop 1
  filter_upwards [T1,big,(len_top B1 q1).eventually hF,eventually_ge_atTop 1] with k h1 h2 h3 hk
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨L1,hk⟩ := hB k
  rw [count_real]
  refine beat k0 (w.one _ L1) h2 hk ?_
  rw [log_len B1 q1] at h3
  have ks : 0 < (k : ℝ)^s := by positivity
  have e1 : (k : ℝ)^(1-s) = k/(k : ℝ)^s := by rw [Real.rpow_sub k0,Real.rpow_one]
  have e2 : Real.logb 2 (c*(k : ℝ)^(1-s)) = Real.logb 2 c+(1-s)*Real.logb 2 k := by
    rw [Real.logb_mul c0.ne' (by positivity),Real.logb_rpow_eq_mul_logb_of_pos k0]
  have e3 : (Real.logb 2 B/k+Real.logb 2 q)^s = (Real.logb 2 B+k*Real.logb 2 q)^s/(k : ℝ)^s := by
    rw [← Real.div_rpow (by positivity) k0.le]; congr 1; field_simp
  simp only [Function.comp_apply] at h2 ⊢
  rw [e2]
  rw [e3] at h1
  have key : c*(k : ℝ)^(1-s)*(Real.logb 2 12+2*(Real.logb 2 c+(1-s)*Real.logb 2 k)
      +C*(Real.logb 2 B+k*Real.logb 2 q)^s) < k := by
    have := mul_lt_mul_of_pos_left h1 k0
    rw [mul_one] at this
    refine lt_of_eq_of_lt ?_ this
    rw [e1]; field_simp; ring
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) key
  linarith

/-- **Corollary 3(b)**: liminf f_k·(log k)/k ≥ 1/(C+2). -/
theorem cor_three_b (w : WalkBound F) {C : ℝ} (C0 : 0 < C)
    (hF : ∀ᶠ M in atTop, F M ≤ (Real.logb 2 M)^C) {c : ℝ} (hc : c < 1/(C+2)) :
    ∀ᶠ k : ℕ in atTop, c*(k/Real.logb 2 k) ≤ (count (k+1) : ℝ)-count k := by
  rcases le_or_gt c 0 with c0 | c0
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [count_real]
    have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    exact (mul_nonpos_of_nonpos_of_nonneg c0 (by positivity)).trans (Nat.cast_nonneg _)
  obtain ⟨B,B1,hB⟩ := walk_freq w (ε := 1/2) (by norm_num)
  have q1 : (1 : ℝ) < 3/2+1/2 := by norm_num
  generalize (3/2 : ℝ)+1/2 = q at *
  have lq : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) q1
  have lB : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) B1
  have T : Tendsto (fun k : ℕ => c*(Real.logb 2 12/Real.logb 2 k+2
      +C*(1+Real.logb 2 (Real.logb 2 B/k+Real.logb 2 q)/Real.logb 2 k))) atTop
      (𝓝 (c*(0+2+C*(1+0)))) := by
    refine Tendsto.const_mul _ (Tendsto.add ((tendsto_const_nhds.div_atTop lg_top).add_const 2)
      (Tendsto.const_mul _ (tendsto_const_nhds.add (Tendsto.div_atTop (a := Real.logb 2 (Real.logb 2 q)) ?_ lg_top))))
    exact (Real.continuousAt_logb lq.ne').tendsto.comp mean_top
  have g' : c*(0+2+C*(1+0)) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hc; linarith
  have T1 := T.eventually_lt_const g'
  have inv := (lg_small one_pos).const_mul (1/c)
  rw [mul_zero] at inv
  filter_upwards [T1,inv.eventually_lt_const one_pos,(len_top B1 q1).eventually hF,
    eventually_ge_atTop 1,lg_top.eventually_ge_atTop (max 1 c)] with k h1 h2 h3 hk hl
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have l1 : 1 ≤ Real.logb 2 k := (le_max_left _ _).trans hl
  have l0 : 0 < Real.logb 2 k := by linarith
  have cl : c ≤ Real.logb 2 k := (le_max_right _ _).trans hl
  obtain ⟨L1,hk⟩ := hB k
  rw [Real.rpow_one] at h2
  have φ1 : 1 ≤ c*(k/Real.logb 2 k) := by
    rw [← mul_div_assoc,le_div_iff₀ l0,one_mul]
    rw [one_div,inv_mul_lt_iff₀ c0,mul_one,div_lt_iff₀ k0] at h2
    exact h2.le
  have φk : c*(k/Real.logb 2 k) ≤ k := by
    rw [← mul_div_assoc,div_le_iff₀ l0]; nlinarith
  rw [count_real]
  refine beat k0 (w.one _ L1) φ1 hk ?_
  rw [log_len B1 q1] at h3
  have m0 : 0 < Real.logb 2 B+k*Real.logb 2 q := by positivity
  have g1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith [w.one _ L1]) h3
  rw [Real.logb_rpow_eq_mul_logb_of_pos m0] at g1
  have g2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) φk
  have e3 : Real.logb 2 (Real.logb 2 B/k+Real.logb 2 q) =
      Real.logb 2 (Real.logb 2 B+k*Real.logb 2 q)-Real.logb 2 k := by
    rw [← Real.logb_div m0.ne' k0.ne']; congr 1; field_simp
  rw [e3] at h1
  have key : c*(k/Real.logb 2 k)*(Real.logb 2 12+2*Real.logb 2 k
      +C*Real.logb 2 (Real.logb 2 B+k*Real.logb 2 q)) < k := by
    have := mul_lt_mul_of_pos_left h1 k0
    rw [mul_one] at this
    refine lt_of_eq_of_lt ?_ this
    field_simp; ring
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) key
  linarith

/-- The second half of the increments. -/
lemma half_sum {v : ℕ → ℝ} {m : ℝ} {n : ℕ} (v0 : 0 ≤ v (n/2)) (m0 : 0 ≤ m)
    (h : ∀ k, n/2 ≤ k → k < n → m ≤ v (k+1)-v k) : (n : ℝ)/2*m ≤ v n := by
  have a : ∀ i, n/2+i ≤ n → (i : ℝ)*m ≤ v (n/2+i) := by
    intro i
    induction i with
    | zero => intro _; simpa using v0
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have b := h (n/2+i) (by omega) (by omega)
      rw [← Nat.add_assoc]; push_cast; linarith
  have b := a (n-n/2) (by omega)
  rw [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at b
  have c : (n : ℝ)/2 ≤ ((n-n/2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ two_pos]; exact_mod_cast (show n ≤ (n-n/2)*2 by omega)
  exact (mul_le_mul_of_nonneg_right c m0).trans b

lemma quarter {n k : ℕ} (hn : 2 ≤ n) (hk : n/2 ≤ k) : (n : ℝ)/4 ≤ k := by
  rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show n ≤ k*4 by omega)

/-- In (a), v(n) is at least of the order n^(2-s). -/
theorem cor_three_a_sum (w : WalkBound F) {C s : ℝ} (C0 : 0 < C) (s0 : 0 < s) (s1 : s < 1)
    (hF : ∀ᶠ M in atTop, Real.logb 2 (F M) ≤ C*(Real.logb 2 M)^s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n : ℝ)^(2-s) ≤ count n := by
  have l0 := Real.logb_pos (b := 2) (by norm_num) (show (1 : ℝ) < 3/2 by norm_num)
  have p : 0 < 1/(C*(Real.logb 2 (3/2))^s) := by positivity
  generalize hD : 1/(C*(Real.logb 2 (3/2))^s) = D at p
  obtain ⟨k₀,h0⟩ := eventually_atTop.mp (cor_three_a w C0 s0 s1 hF (c := D/2) (by linarith))
  refine ⟨D/4*(1/4)^(1-s),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*k₀+2)] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := half_sum (v := fun n => (count n : ℝ)) (n := n) (m := D/2*((n : ℝ)/4)^(1-s))
    (Nat.cast_nonneg _) (by positivity) fun k h1 _ => by
      refine le_trans ?_ (h0 k (by omega))
      have := Real.rpow_le_rpow (by positivity) (quarter (by omega) h1) (show 0 ≤ 1-s by linarith)
      gcongr
  refine le_trans (le_of_eq ?_) this
  rw [show (n : ℝ)/4 = 1/4*n by ring,Real.mul_rpow (by norm_num) n0.le,
    show 2-s = 1+(1-s) by ring,Real.rpow_add n0,Real.rpow_one]
  ring

/-- In (b), v(n) is at least of the order n²/log n. -/
theorem cor_three_b_sum (w : WalkBound F) {C : ℝ} (C0 : 0 < C)
    (hF : ∀ᶠ M in atTop, F M ≤ (Real.logb 2 M)^C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*((n : ℝ)^2/Real.logb 2 n) ≤ count n := by
  have p : 0 < 1/(C+2) := by positivity
  generalize hD : 1/(C+2) = D at p
  obtain ⟨k₀,h0⟩ := eventually_atTop.mp (cor_three_b w C0 hF (c := D/2) (by linarith))
  refine ⟨D/16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*k₀+4)] with n hn
  have n1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ln := Real.logb_pos (b := 2) (by norm_num) n1
  have := half_sum (v := fun n => (count n : ℝ)) (n := n) (m := D/2*((n : ℝ)/4/Real.logb 2 n))
    (Nat.cast_nonneg _) (by positivity) fun k h1 h2 => by
      refine le_trans ?_ (h0 k (by omega))
      have k1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      have lk := Real.logb_pos (b := 2) (by norm_num) k1
      have le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith)
        (show (k : ℝ) ≤ n by exact_mod_cast h2.le)
      have q := quarter (show 2 ≤ n by omega) h1
      gcongr
  refine le_trans (le_of_eq ?_) this
  ring

end Kol.Bc
#print axioms Kol.Bc.cor_three
#print axioms Kol.Bc.cor_three_a
#print axioms Kol.Bc.cor_three_b
#print axioms Kol.Bc.cor_three_a_sum
#print axioms Kol.Bc.cor_three_b_sum
