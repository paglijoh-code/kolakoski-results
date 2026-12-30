import DcMass
import KolakoskiCore.PhaseFibre

/-! Rows, the critical depth and multiplicities; dekking-chain, inequality (1) and Corollary 2. -/

namespace Kol.Dc
open List Finset Kol.FG Filter Topology

/-- The number of cuts of row `r`. -/
def N (r : ℕ) : ℕ := u (r+1)-u r
/-- Row `r`: the cuts `u_r, …, u_{r+1}-1`. -/
def I (r : ℕ) : Finset ℕ := Finset.Ico (u r) (u (r+1))

lemma u_step (r : ℕ) : u (r+1) = P (u r) := by
  unfold u; rw [Function.iterate_succ_apply']
lemma u_add (n g : ℕ) : u (g+n) = P^[n] (u g) := by
  unfold u; rw [← Function.iterate_add_apply, Nat.add_comm]
lemma two_le_u (r : ℕ) : 2 ≤ u r := le_P_iter r 2

lemma first_rows : (List.range 9).map N = [1,2,2,3,5,8,11,16,25] := by decide +kernel

lemma P_le_two (a b : ℕ) (h : a ≤ b) : P b ≤ P a+2*(b-a) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih => rw [P_succ]; have := val_le_two (k b); omega

lemma N_double (r : ℕ) : N (r+1) ≤ 2*N r := by
  unfold N
  have h : u r ≤ u (r+1) := by rw [u_step r]; exact le_P_iter 1 _
  have := P_le_two _ _ h
  rw [u_step (r+1)]; nth_rw 2 [u_step r]; omega

lemma N_le (r : ℕ) : N r ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; have := N_double r; omega

lemma N_third (r : ℕ) : N r+N r/3 ≤ N (r+1) := by
  unfold N
  have h : u r ≤ u (r+1) := by rw [u_step r]; exact le_P_iter 1 _
  have := SRB.P_third (u r) (u (r+1)-u r)
  rw [Nat.add_sub_cancel' h] at this
  have e1 := u_step (r+1)
  have e2 := u_step r
  omega

/-- `N_{j+1} ≥ (4/3)N_j - 2/3`. -/
lemma N_grow (r : ℕ) : (4/3:ℝ)*N r-2/3 ≤ N (r+1) := by
  have h := N_third r
  have : 4*N r ≤ 3*N (r+1)+2 := by omega
  have : (4*N r:ℝ) ≤ 3*N (r+1)+2 := by exact_mod_cast this
  linarith

/-- `N_r ≥ (2/3)(4/3)^r` for `r ≥ 8`. -/
lemma N_lower (r : ℕ) (h : 8 ≤ r) : (2/3:ℝ)*(4/3)^r ≤ N r := by
  have a : (2/3:ℝ)*(4/3)^r+2 ≤ N r := by
    induction r, h using Nat.le_induction with
    | base =>
      have : N 8 = 25 := by decide +kernel
      rw [this]; norm_num
    | succ r h ih => rw [pow_succ]; linarith [N_grow r]
  linarith

lemma crit_ex (r : ℕ) : ∃ n, N r ≤ 2*3^n := ⟨r, by
  have := N_le r; have : 2^r ≤ 3^r := Nat.pow_le_pow_left (by norm_num) r
  omega⟩

/-- The critical depth: the least `n` with `2·3ⁿ ≥ N_r`. -/
def crit (r : ℕ) : ℕ := Nat.find (crit_ex r)

lemma crit_spec (r : ℕ) : N r ≤ 2*3^(crit r) := Nat.find_spec (crit_ex r)
lemma crit_low {r : ℕ} (h : 1 ≤ crit r) : 2*3^(crit r-1) < N r :=
  not_le.1 (Nat.find_min (crit_ex r) (by unfold crit at *; omega))
lemma crit_le (r : ℕ) : crit r ≤ r := Nat.find_min' _ (by
  have := N_le r; have : 2^r ≤ 3^r := Nat.pow_le_pow_left (by norm_num) r
  omega)

/-- `n(r) ≥ 0.26 r - 1`. -/
lemma crit_ge (r : ℕ) (h : 8 ≤ r) : (0.26:ℝ)*r-1 ≤ crit r := by
  have a : (2/3:ℝ)*(4/3)^r ≤ 2*3^(crit r) := (N_lower r h).trans (by exact_mod_cast crit_spec r)
  have b : (4/3:ℝ)^r ≤ 3^(crit r+1) := by rw [pow_succ]; linarith
  have c := Real.log_le_log (by positivity) b
  rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at c
  have d : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [d] at c
  have t := Real.log_two_gt_d9
  have s := Real.log_three_lt_d9
  have s' := Real.log_three_gt_d9
  push_cast at c
  have e : (0.26:ℝ)*Real.log 3 ≤ 2*Real.log 2-Real.log 3 := by linarith
  have g := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) r)
  have : (0.26*r:ℝ)*Real.log 3 ≤ (crit r+1)*Real.log 3 := by linarith
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

/-- `n(r) ≤ 0.64 r + 1`. -/
lemma crit_upper (r : ℕ) : (crit r:ℝ) ≤ 0.64*r+1 := by
  by_cases h : crit r = 0
  · rw [h]; push_cast; positivity
  have a := crit_low (Nat.one_le_iff_ne_zero.2 h)
  have b : 3^(crit r-1) ≤ 2^r := by have := N_le r; omega
  have b' : (3:ℝ)^(crit r-1) ≤ 2^r := by exact_mod_cast b
  have c := Real.log_le_log (by positivity) b'
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)] at c
  have t := Real.log_two_lt_d9
  have s' := Real.log_three_gt_d9
  have e : Real.log 2 ≤ 0.64*Real.log 3 := by linarith
  have g := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) r)
  have : ((crit r:ℝ)-1)*Real.log 3 ≤ (0.64*r)*Real.log 3 := by push_cast at c; linarith
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

lemma crit_top : Tendsto crit atTop atTop := by
  have a : Tendsto (fun r : ℕ => (0.26:ℝ)*r-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop 8] with r h using crit_ge r h) a)

/-- `C_{r,n}(y)`: the number of cuts of row `r-n` with key `y`; here `g = r-n` is the row. -/
def C (g n : ℕ) (y : List Bool) : ℕ := ((I g).filter fun i => keyK n i = y).card
/-- The largest multiplicity of a key of depth `n` in row `g`. -/
def Cm (g n : ℕ) : ℕ := (KS n).sup (C g n)
/-- `C_max(r)`. -/
def Cmax (r : ℕ) : ℕ := Cm (r-crit r) (crit r)

lemma C_le (g n : ℕ) (y : List Bool) : C g n y ≤ Cm g n := by
  by_cases h : y ∈ KS n
  · exact Finset.le_sup (f := C g n) h
  · have : C g n y = 0 := by
      unfold C; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i - rfl; exact h (mem_KS.2 (length_keyK n i))
    omega

/-- The tiles of the cuts of row `g` fill row `g+n`. -/
lemma fill (g n : ℕ) : ∑ y ∈ KS n, C g n y*Lty y = N (g+n) := by
  have t : ∀ b, u g ≤ b → ∑ i ∈ Finset.Ico (u g) b, Lty (keyK n i) = P^[n] b-P^[n] (u g) := by
    intro b h
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [Finset.sum_Ico_succ_top h, ih]
      have e : Lty (keyK n b) = P^[n] (b+1)-P^[n] b := by unfold Lty; rw [Wty_keyK, length_seg]
      have m1 := P_iter_mono n h
      have m2 := P_iter_mono n (Nat.le_succ b)
      simp only [Nat.succ_eq_add_one] at m1 m2
      rw [e]; omega
  have h : u g ≤ u (g+1) := by rw [u_step g]; exact le_P_iter 1 _
  have q := t _ h
  unfold N
  rw [show g+n+1 = (g+1)+n by omega, u_add n (g+1), u_add n g, ← q]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ico (u g) (u (g+1))) (t := KS n) (g := keyK n)
    (fun i _ => mem_KS.2 (length_keyK n i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun i hi => congrArg Lty (Finset.mem_filter.1 hi).2, Finset.sum_const, smul_eq_mul]
  rfl

/-- The total length of the keys of depth `n` occupied in row `g`. -/
noncomputable def S (g n : ℕ) : ℝ := ∑ y ∈ (KS n).filter (fun y => 0 < C g n y), (Lty y:ℝ)

lemma S_le (g n : ℕ) : S g n ≤ M n := by
  unfold S M
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · obtain ⟨i, hi⟩ := Finset.card_pos.1 h
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
    have o : ∃ i, 2 ≤ i ∧ keyK n i = y := ⟨i, (two_le_u g).trans (Finset.mem_Ico.1 a).1, b⟩
    unfold f; rw [ite_eq_left o]
  · exact f_nonneg _ _

/-- **Theorem 1**, inequality (2). `S (r-n) n` is the sum of `L_n(y)` over the keys with
`C_{r,n}(y) > 0`. -/
theorem theorem_one {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) (r n : ℕ) :
    S (r-n) n ≤ 2*3^n*(1-q h Z)^(n/(h+1)) := (S_le _ _).trans (mass_le hZ n)

/-- `c_n = N_r/(2·3ⁿ)`, `R_n = C_{r,n}/c_n`, `H_n = L_n/(2·3ⁿ)`. -/
noncomputable def cc (r n : ℕ) : ℝ := N r/(2*3^n)
noncomputable def R (r n : ℕ) (y : List Bool) : ℝ := C (r-n) n y/cc r n
noncomputable def hh (n : ℕ) (y : List Bool) : ℝ := Lty y/(2*3^n)
noncomputable def Ex (r n : ℕ) (b : ℝ) : ℝ := ∑ y ∈ KS n, hh n y*max (R r n y-b) 0

lemma N_pos (r : ℕ) : 0 < N r := by
  induction r with
  | zero => decide
  | succ r ih => have := N_third r; omega

lemma mean_one {r n : ℕ} (hn : n ≤ r) : ∑ y ∈ KS n, hh n y*R r n y = 1 := by
  have a := fill (r-n) n
  rw [Nat.sub_add_cancel hn] at a
  have b : ∑ y ∈ KS n, (C (r-n) n y:ℝ)*Lty y = N r := by exact_mod_cast a
  have p : (0:ℝ) < N r := by exact_mod_cast N_pos r
  have e : ∀ y ∈ KS n, hh n y*R r n y = (C (r-n) n y*Lty y)*(1/N r) := by
    intro y _; unfold hh R cc; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, b]; field_simp

/-- **Theorem 1**, the general form with the excess `E_{r,n}(b)`. -/
theorem theorem_one_excess {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) {r n : ℕ} (hn : n ≤ r)
    {b : ℝ} (hb : 0 ≤ b) : 1-Ex r n b ≤ b*(1-q h Z)^(n/(h+1)) := by
  have a : 1-Ex r n b ≤ b*(S (r-n) n/(2*3^n)) := by
    rw [← mean_one hn]; unfold Ex S
    rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have nn : 0 ≤ hh n y := by unfold hh; positivity
    split_ifs with c
    · have m : R r n y-max (R r n y-b) 0 ≤ b := by linarith [le_max_left (R r n y-b) 0]
      have := mul_le_mul_of_nonneg_left m nn
      unfold hh at *; linarith
    · have z : R r n y = 0 := by
        unfold R; rw [Nat.eq_zero_of_not_pos c]; simp
      rw [z]; have := mul_nonneg nn (le_max_right (0-b) 0); simp only [zero_div, mul_zero]; linarith
  refine a.trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [div_le_iff₀ (by positivity)]
  linarith [theorem_one hZ r n]

/-- `U_r`, the fair mass of the keys occupied at the critical depth. -/
noncomputable def U (r : ℕ) : ℝ := S (r-crit r) (crit r)/(2*3^(crit r))

lemma N_le_S (g n : ℕ) : (N (g+n):ℝ) ≤ Cm g n*S g n := by
  rw [← fill g n]; push_cast; unfold S
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with c
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast C_le g n y) (by positivity)
  · rw [Nat.eq_zero_of_not_pos c]; simp

lemma Cmax_pos (r : ℕ) : 0 < Cmax r := by
  by_contra h
  have a := N_le_S (r-crit r) (crit r)
  have z : Cm (r-crit r) (crit r) = 0 := Nat.eq_zero_of_not_pos h
  rw [z, Nat.sub_add_cancel (crit_le r)] at a
  have : (0:ℝ) < N r := by exact_mod_cast N_pos r
  simp only [Nat.cast_zero, zero_mul] at a; linarith

/-- Inequality (1), first part. -/
theorem one_a (r : ℕ) : (N r:ℝ)/(2*3^(crit r)*Cmax r) ≤ U r := by
  have a := N_le_S (r-crit r) (crit r)
  rw [Nat.sub_add_cancel (crit_le r)] at a
  have p : (0:ℝ) < Cmax r := by exact_mod_cast Cmax_pos r
  unfold U
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2*3^(crit r) by positivity)
  unfold Cmax at *; linarith

/-- Inequality (1), second part. -/
theorem one_b {r : ℕ} (h : 1 ≤ crit r) : 1/(3*(Cmax r:ℝ)) < U r := by
  refine lt_of_lt_of_le ?_ (one_a r)
  have p : (0:ℝ) < Cmax r := by exact_mod_cast Cmax_pos r
  have a := crit_low h
  have b : 2*3^(crit r) < 3*N r := by
    have : 3^(crit r) = 3^(crit r-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel h]
    omega
  have b' : (2*3^(crit r):ℝ) < 3*N r := by exact_mod_cast b
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := mul_lt_mul_of_pos_right b' p
  linarith

lemma U_le {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) (r : ℕ) :
    U r ≤ (1-q h Z)^(crit r/(h+1)) := by
  unfold U; rw [div_le_iff₀ (by positivity)]
  linarith [theorem_one hZ r (crit r)]

/-- **Corollary 2**, for a set of keys that no cut `i ≥ 2` carries. -/
theorem corollary_two {h : ℕ} {Z : Finset (List Bool)} (hZ : Miss h Z) {r : ℕ} (c : 1 ≤ crit r) :
    ((1-q h Z)^(crit r/(h+1)))⁻¹/3 < Cmax r := by
  have a := (one_b c).trans_le (U_le hZ r)
  have p : (0:ℝ) < Cmax r := by exact_mod_cast Cmax_pos r
  have o : 0 < (1-q h Z)^(crit r/(h+1)) := by have := q_lt hZ; exact pow_pos (by linarith) _
  rw [div_lt_iff₀ (by positivity)] at a
  rw [div_lt_iff₀ (by norm_num), inv_lt_iff_one_lt_mul₀ o]
  linarith

lemma miss_one {h : ℕ} {y : List Bool} (hy : OM.Misses h y) : Miss h {y} :=
  ⟨Finset.singleton_subset_iff.2 (mem_KS.2 hy.1), fun i _ m => hy.2 i (Finset.mem_singleton.1 m)⟩

lemma misses_of_not (h : ¬ Tgt.Dekking) : ∃ h y, OM.Misses h y := by
  obtain ⟨w, hw, ho⟩ : ∃ w, DB.Smooth w ∧ ¬ Tgt.IsFactor w := by simpa [Tgt.Dekking] using h
  exact OM.misses_of_omitted hw fun ⟨a, ha⟩ => ho ⟨a, ha⟩

/-- A missed key makes `U_r` exponentially small in the critical depth. -/
theorem U_decay {h : ℕ} {y : List Bool} (hy : OM.Misses h y) :
    ∃ c > (0:ℝ), ∀ r, Real.log (U r) ≤ -c*crit r+c*(h+1) := by
  have hZ := miss_one hy
  have q0 := q_pos hZ.1 (Finset.singleton_nonempty y)
  have q1 := q_lt hZ
  set p := 1-q h {y} with hp
  have p0 : 0 < p := by linarith
  have l : Real.log p < 0 := Real.log_neg p0 (by linarith)
  refine ⟨-Real.log p/(h+1), div_pos (by linarith) (by positivity), fun r => ?_⟩
  have u0 : 0 < U r := by
    have a := one_a r
    have : (0:ℝ) < N r := by exact_mod_cast N_pos r
    have : (0:ℝ) < Cmax r := by exact_mod_cast Cmax_pos r
    exact lt_of_lt_of_le (by positivity) a
  have a := Real.log_le_log u0 (U_le hZ r)
  rw [Real.log_pow] at a
  have d : (crit r:ℝ) ≤ (h+1)*((crit r/(h+1):ℕ):ℝ)+(h+1) := by
    have := Nat.lt_div_mul_add (a := crit r) (b := h+1) (by omega)
    have e : crit r ≤ (h+1)*(crit r/(h+1))+(h+1) := by rw [Nat.mul_comm]; omega
    exact_mod_cast e
  have e := mul_le_mul_of_nonneg_left d (show 0 ≤ -Real.log p/(h+1) from (div_pos (by linarith) (by positivity)).le)
  have g : -Real.log p/(h+1)*((h+1)*((crit r/(h+1):ℕ):ℝ)+(h+1)) =
      -(((crit r/(h+1):ℕ):ℝ)*Real.log p)+-Real.log p/(h+1)*(h+1) := by field_simp; ring
  rw [g] at e; linarith

/-- **Corollary 2**, `U` half: if `U_r ≥ e^{-o(n)}` along some rows, every smooth word is in K. -/
theorem dekking_of_U {s : ℕ → ℕ} (hs : StrictMono s) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ j, Real.exp (-(e j*crit (s j))) ≤ U (s j)) : Tgt.Dekking := by
  by_contra H
  obtain ⟨h0, y, hy⟩ := misses_of_not H
  obtain ⟨c, c0, hc⟩ := U_decay hy
  have t : Tendsto (fun j => (crit (s j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (crit_top.comp hs.tendsto_atTop)
  have e1 := he.eventually_lt_const (show (0:ℝ) < c/2 by linarith)
  have e2 := t.eventually_gt_atTop (2*(h0+1:ℝ))
  obtain ⟨j, a, b⟩ := (e1.and e2).exists
  have g := Real.log_le_log (Real.exp_pos _) (h j)
  rw [Real.log_exp] at g
  have k1 := hc (s j)
  have p : (0:ℝ) ≤ crit (s j) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right a.le p, mul_lt_mul_of_pos_left b c0]

/-- **Corollary 2**, `C_max` half. -/
theorem dekking_of_Cmax {s : ℕ → ℕ} (hs : StrictMono s) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ j, (Cmax (s j):ℝ) ≤ Real.exp (e j*crit (s j))) : Tgt.Dekking := by
  have t : Tendsto (fun j => (crit (s j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (crit_top.comp hs.tendsto_atTop)
  have z : Tendsto (fun j => e j+Real.log 3/(crit (s j):ℝ)) atTop (𝓝 0) := by
    simpa using he.add (t.const_div_atTop (Real.log 3))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (t.eventually_ge_atTop 1)
  refine dekking_of_U (s := fun j => s (J+j)) (e := fun j => e (J+j)+Real.log 3/(crit (s (J+j)):ℝ))
    (fun a b h => hs (by omega)) (z.comp (tendsto_atTop_mono (fun j => Nat.le_add_left j J) tendsto_id)) fun j => ?_
  have c1 := hJ (J+j) (by omega)
  have c1' : 1 ≤ crit (s (J+j)) := by exact_mod_cast c1
  refine le_trans ?_ (one_b c1').le
  have p : (0:ℝ) < Cmax (s (J+j)) := by exact_mod_cast Cmax_pos _
  have w : (e (J+j)+Real.log 3/(crit (s (J+j)):ℝ))*crit (s (J+j)) = e (J+j)*crit (s (J+j))+Real.log 3 := by
    field_simp
  rw [w, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), one_div]
  exact inv_anti₀ (by positivity) (by linarith [h (J+j)])

end Kol.Dc
#print axioms Kol.Dc.dekking_of_Cmax
#print axioms Kol.Dc.theorem_one_excess
#print axioms Kol.Dc.corollary_two
