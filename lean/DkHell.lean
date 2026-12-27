import DkCoin

/-! dekking-law, Theorem 4.1(c): the Hellinger sum over the words of length n. -/
namespace Kol.Dk
open List Kol.CX MeasureTheory
variable {u v w : List Bool} {h n : ℕ}

/-- A_n = Σ √(μ[w] λ[w]) over the smooth words of length n. -/
noncomputable def An (n : ℕ) : ℝ := ∑ w ∈ wn LS n, √(m w*l w)

/-- Cauchy–Schwarz on a refinement. -/
theorem refine_le {P Q : Finset (List Bool)} (hp : ∀ q ∈ Q, ∃ p ∈ P, p <+: q)
    (hq : ∀ u ∈ Q, ∀ v ∈ Q, u <+: v → u = v) :
    ∑ q ∈ Q, √(m q*l q) ≤ ∑ p ∈ P, √(m p*l p) := by
  classical
  choose! f hf hg using hp
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) hf]
  refine Finset.sum_le_sum fun p _ => ?_
  have dj : (((Q.filter fun q => f q = p) : Finset (List Bool)) : Set (List Bool)).PairwiseDisjoint Cy := by
    intro u hu v hv ne
    have hu := (Finset.mem_filter.1 hu).1
    have hv := (Finset.mem_filter.1 hv).1
    exact Cy_disj (fun a => ne (hq u hu v hv a)) fun a => ne (hq v hv u hu a).symm
  have sub : (⋃ w ∈ Q.filter fun q => f q = p, Cy w) ⊆ Cy p := by
    refine Set.iUnion₂_subset fun w hw => ?_
    obtain ⟨a,b⟩ := Finset.mem_filter.1 hw
    exact Cy_sub (b ▸ hg w a)
  have sm : ∑ w ∈ Q.filter fun q => f q = p, m w ≤ m p := by
    rw [← mu1_Cy p,Finset.sum_congr rfl fun w _ => (mu1_Cy w).symm,
      ← measureReal_biUnion_finset dj fun w _ => meas_Cy w]
    exact measureReal_mono sub (measure_ne_top _ _)
  have sl : ∑ w ∈ Q.filter fun q => f q = p, l w ≤ l p := by
    rw [← lam_Cy p,Finset.sum_congr rfl fun w _ => (lam_Cy w).symm,
      ← measureReal_biUnion_finset dj fun w _ => meas_Cy w]
    exact measureReal_mono sub (measure_ne_top _ _)
  rw [Real.sqrt_mul (m_nonneg p),Finset.sum_congr rfl fun w _ => Real.sqrt_mul (m_nonneg w) (l w)]
  refine (Real.sum_sqrt_mul_sqrt_le _ m_nonneg l_nonneg).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt sm) (Real.sqrt_le_sqrt sl) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ### Lengths and masses -/
/-- **(4.1)**, keeping the last derivative. -/
theorem degree_ge' : ∀ (n : ℕ) {w : List Bool}, DB.Smooth w → (∀ j < n, 2 ≤ (DB.Dw^[j] w).length) →
    (w.length+7 : ℝ) ≤ (5/3)^n*((DB.Dw^[n] w).length+7)
  | 0,w,_,_ => by simp
  | n+1,w,hw,k => by
    have i := degree_ge' n (Dek.smooth_Dw hw) fun j hj => k (j+1) (by omega)
    have u : (3*(w.length+7) : ℝ) ≤ 5*((DB.Dw w).length+7) := by
      exact_mod_cast len_up hw (k 0 (by omega))
    rw [pow_succ,Function.iterate_succ_apply]; linarith

/-- A long word has mass at most m_h. -/
theorem mass_long (hw : DB.Smooth w) (g : (5/3:ℝ)^h*7 < w.length+7) : m w ≤ mM h := by
  obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
  have d := degree_ge' n hw a
  rw [mass hw a b]
  have mono {i j : ℕ} (q : (5/3:ℝ)^i < (5/3)^j) : i < j := (pow_lt_pow_iff_right₀ (by norm_num)).1 q
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b with e | e
  · rw [e] at d ⊢
    have : h < n := mono (by push_cast at d; linarith)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt this
    have : (3:ℝ)^h ≤ 3^(h+k) := pow_le_pow_right₀ (by norm_num) (by omega)
    unfold mM
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_succ]; push_cast; nlinarith [pow_pos (by norm_num : (0:ℝ) < 3) h]
  · rw [e] at d ⊢
    have : h < n+1 := mono (by
      rw [pow_succ]; push_cast at d
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 5/3) n])
    refine le_trans (le_of_eq ?_) (mM_le (by omega : h ≤ n))
    unfold mM; norm_num

/-- **(4.2)**: a word of mass m_{H+2} has length at least 2+(4/3)^H. -/
theorem long_mass (hw : DB.Smooth w) (g : m w = mM (h+2)) : 2+(4/3)^h ≤ (w.length:ℝ) := by
  obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
  rw [mass hw a b,mM,one_div,one_div,inv_inj] at g
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b with e | e
  · rw [e] at g
    have := no_pow (i := n) (j := h+2) (a := 1) (b := 2) (by
      have : (1:ℝ)*3^n = 2*3^(h+2) := by rw [← g]; push_cast; ring
      exact_mod_cast this) (by norm_num) (by norm_num)
    omega
  · rw [e] at g
    have q : (3:ℝ)^n = 3^(h+2) := by push_cast at g; linarith
    have : n = h+2 := pow_right_injective₀ (by norm_num) (by norm_num) q
    subst this
    exact degree_le h hw e a

lemma wn_len (h : w ∈ wn LS n) : w.length = n := (mem_wn.1 h).1
lemma wn_smooth (h : w ∈ wn LS n) : DB.Smooth w := (mem_wn.1 h).2

theorem An_le (g : (5/3:ℝ)^h*7 < n+7) : An n ≤ rh^h := by
  rw [← hellinger]
  refine refine_le (fun q hq => ?_) fun u hu v hv p => p.eq_of_length (by rw [wn_len hu,wn_len hv])
  obtain ⟨p,a,b⟩ := Sh_prefix (h := h) (wn_smooth hq) (mass_long (wn_smooth hq) (by rwa [wn_len hq]))
  exact ⟨p,mem_Sf.2 a,b⟩

theorem An_ge (g : (n:ℝ) ≤ 2+(4/3)^h) : rh^(h+2) ≤ An n := by
  rw [← hellinger]
  refine refine_le (fun q hq => ?_) fun u hu v hv p => Sh_anti (mem_Sf.1 hu) (mem_Sf.1 hv) p
  have Q := mem_Sf.1 hq
  have : n ≤ q.length := by exact_mod_cast g.trans (long_mass Q.1 (Sh_mass Q))
  exact ⟨q.take n,mem_wn.2 ⟨by rw [length_take]; omega,DB.smooth_prefix (take_prefix _ _) Q.1⟩,
    take_prefix _ _⟩

/-! ### The exponents -/
noncomputable def ea : ℝ := Real.log (1/rh)/Real.log (5/3)
noncomputable def eb : ℝ := Real.log (1/rh)/Real.log (4/3)

lemma rh_rpow {b y : ℝ} (hb : 1 < b) (hy : 0 < y) :
    rh^(Real.log y/Real.log b) = y^(-(Real.log (1/rh)/Real.log b)) := by
  have := Real.log_pos hb
  rw [Real.rpow_def_of_pos rh_pos,Real.rpow_def_of_pos hy,one_div,Real.log_inv]
  congr 1; ring

/-- **Theorem 4.1(c)**, upper bound. -/
theorem upper (hn : 1 ≤ n) : An n ≤ min 1 (rh⁻¹*7^ea*(n:ℝ)^(-ea)) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < Real.log (5/3) := Real.log_pos (by norm_num)
  have ap : 0 < ea := div_pos (Real.log_pos (by rw [lt_div_iff₀ rh_pos]; linarith [rh_lt])) lp
  refine le_min ?_ ?_
  · have := An_le (h := 0) (n := n) (by norm_num; omega)
    simpa using this
  set y : ℝ := (n+7)/7
  have y1 : 1 < y := by rw [lt_div_iff₀ (by norm_num)]; linarith
  set t : ℝ := Real.log y/Real.log (5/3)-1
  have key : (5/3:ℝ)^⌈t⌉₊*7 < n+7 := by
    rw [← lt_div_iff₀ (by norm_num)]
    change _ < y
    rcases le_or_gt t 0 with q | q
    · rw [Nat.ceil_eq_zero.2 q,pow_zero]; exact y1
    · have c := Nat.ceil_lt_add_one q.le
      rw [← Real.log_lt_log_iff (by positivity) (by linarith),Real.log_pow,← lt_div_iff₀ lp]
      change _ < t+1 at c
      simpa [t] using c
  refine (An_le key).trans ?_
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_ge rh_pos rh_lt.le (Nat.le_ceil t)).trans ?_
  rw [Real.rpow_sub rh_pos,Real.rpow_one,rh_rpow (by norm_num) (by linarith)]
  change y^(-ea)/rh ≤ _
  have q : y^(-ea) ≤ ((n:ℝ)/7)^(-ea) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by unfold y; linarith) (by linarith)
  rw [Real.div_rpow (x := (n:ℝ)) (by linarith) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 7),div_inv_eq_mul] at q
  rw [div_eq_inv_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (q.trans (le_of_eq (mul_comm _ _))) (inv_nonneg.2 rh_pos.le)

/-- **Theorem 4.1(c)**, lower bound. -/
theorem lower (hn : 1 ≤ n) : rh^3*(n:ℝ)^(-eb) ≤ An n := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  set t : ℝ := Real.log n/Real.log (4/3)
  have t0 : 0 ≤ t := div_nonneg (Real.log_nonneg n1) lp.le
  have key : (n:ℝ) ≤ 2+(4/3)^⌈t⌉₊ := by
    have : (n:ℝ) ≤ (4/3)^⌈t⌉₊ := by
      rw [← Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow,← div_le_iff₀ lp]
      exact Nat.le_ceil t
    linarith
  refine le_trans ?_ (An_ge key)
  have e : (n:ℝ)^(-eb) = rh^t := (rh_rpow (by norm_num) (by linarith)).symm
  rw [e,← Real.rpow_natCast rh 3,← Real.rpow_natCast rh (_+2),← Real.rpow_add rh_pos]
  refine Real.rpow_le_rpow_of_exponent_ge rh_pos rh_lt.le ?_
  have := Nat.ceil_lt_add_one t0
  push_cast; linarith

/-! ### Values -/
lemma log_box {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    2*(x+x^3/3) ≤ Real.log ((1+x)/(1-x)) ∧
      Real.log ((1+x)/(1-x)) ≤ 2*(x+x^3/3+x^5/5+x^7/7+x^9/(1-x^2)) := by
  have a := Real.sum_range_le_log_div h0 h1 2
  have b := Real.log_div_le_sum_range_add h0 h1 4
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at a b
  norm_num at a b
  constructor <;> linarith

lemma log53 : 510825/1000000 < Real.log (5/3) ∧ Real.log (5/3) < 510826/1000000 := by
  have a := Real.sum_range_le_log_div (x := 1/4) (by norm_num) (by norm_num) 7
  have b := Real.log_div_le_sum_range_add (x := 1/4) (by norm_num) (by norm_num) 7
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at a b
  norm_num at a b
  constructor <;> linarith
lemma log43 : 287682/1000000 < Real.log (4/3) ∧ Real.log (4/3) < 287683/1000000 := by
  have a := Real.sum_range_le_log_div (x := 1/7) (by norm_num) (by norm_num) 5
  have b := Real.log_div_le_sum_range_add (x := 1/7) (by norm_num) (by norm_num) 5
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at a b
  norm_num at a b
  constructor <;> linarith

lemma rh_fine : 9855985/10000000 < rh ∧ rh < 9855987/10000000 := by
  have a : √6 < 2.4494898 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have a' : 2.4494897 < √6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b : √3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b' : 1.7320508 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have e : 1/√6 = √6/6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),Real.mul_self_sqrt (by norm_num),one_mul]
  have f : 1/√3 = √3/3 := by
    rw [div_eq_div_iff (by positivity) (by norm_num),Real.mul_self_sqrt (by norm_num),one_mul]
  rw [rh,e,f]; constructor <;> linarith

lemma log_rh : 145059/10000000 < Real.log (1/rh) ∧ Real.log (1/rh) < 145063/10000000 := by
  have ⟨a,b⟩ := rh_fine
  have p := rh_pos
  constructor
  · have q := (log_box (x := 144013/19855987) (by norm_num) (by norm_num)).1
    have e : ((1+144013/19855987)/(1-144013/19855987):ℝ) = 1/(9855987/10000000) := by norm_num
    have : Real.log (1/(9855987/10000000)) < Real.log (1/rh) :=
      Real.log_lt_log (by norm_num) (one_div_lt_one_div_of_lt p b)
    rw [e] at q
    refine lt_of_lt_of_le ?_ (q.trans this.le)
    norm_num
  · have q := (log_box (x := 144015/19855985) (by norm_num) (by norm_num)).2
    have e : ((1+144015/19855985)/(1-144015/19855985):ℝ) = 1/(9855985/10000000) := by norm_num
    have : Real.log (1/rh) < Real.log (1/(9855985/10000000)) :=
      Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt (by norm_num) a)
    rw [e] at q
    refine lt_of_lt_of_le (this.trans_le q) ?_
    norm_num

/-- a = 0.02839… and b = 0.05042…. -/
theorem exponents : (2839/100000 < ea ∧ ea < 284/10000) ∧ 5042/100000 < eb ∧ eb < 5043/100000 := by
  have ⟨a,b⟩ := log_rh
  have ⟨c,d⟩ := log53
  have ⟨e,f⟩ := log43
  unfold ea eb
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

end Kol.Dk
#print axioms Kol.Dk.upper
#print axioms Kol.Dk.lower
#print axioms Kol.Dk.exponents
