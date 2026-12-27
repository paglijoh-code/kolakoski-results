import DkPress

/-! dekking-law, Theorem B: the power sums S_r(n) of the word masses decay like n^(-s(r)). -/
namespace Kol.Dk
open Kol.CX Kol.TT Kol.TZ Kol.FG Kol.FL Kol.DZ.Ray MeasureTheory Filter Topology
variable {r t s : ℝ} {k n : ℕ}

lemma MM_up (ht : 1 ≤ t) {b : ℝ} (hb : FF t < b) : ∃ C > 0, ∀ k, MM k t ≤ C*Real.exp (k*b) := by
  have p k := MM_pos (t := t) (by linarith) k
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_FF ht).eventually (gt_mem_nhds hb))
  have q (k : ℕ) (hk : N+1 ≤ k) : MM k t ≤ Real.exp (k*b) := by
    have h := hN k (by omega)
    have k0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [div_lt_iff₀ k0] at h
    rw [← Real.log_le_iff_le_exp (p k)]; linarith
  have f0 (k : ℕ) : 0 < MM k t*Real.exp (-(k*b)) := mul_pos (p k) (Real.exp_pos _)
  have S0 : 0 ≤ ∑ j ∈ Finset.range (N+1), MM j t*Real.exp (-(j*b)) := Finset.sum_nonneg fun j _ => (f0 j).le
  refine ⟨1+∑ j ∈ Finset.range (N+1), MM j t*Real.exp (-(j*b)),by linarith,fun k => ?_⟩
  by_cases hk : N+1 ≤ k
  · exact (q k hk).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  · have h := Finset.single_le_sum (f := fun j : ℕ => MM j t*Real.exp (-(j*b))) (fun j _ => (f0 j).le)
      (Finset.mem_range.2 (not_le.1 hk))
    have e : MM k t = MM k t*Real.exp (-(k*b))*Real.exp (k*b) := by
      rw [mul_assoc,← Real.exp_add]; simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- The two roots of one letter and the empty root, together. -/
noncomputable def GG (r : ℝ) (n k : ℕ) : ℝ := ce r*Gn n none k+cl r*(Gn n (some true) k+Gn n (some false) k)

lemma pp_nonneg (n : ℕ) (u : List Bool) : 0 ≤ pp n u := le_max_right _ _
lemma pp_up (ht : 1 ≤ t) (hn : 1 ≤ n) (u : List Bool) : pp n u ≤ (n:ℝ)^(1-t)*yy u^t := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have y0 := yy_pos u
  refine max_le ?_ (by positivity)
  by_cases h : (n:ℝ) ≤ yy u
  · have a : (n:ℝ)^(t-1) ≤ yy u^(t-1) := Real.rpow_le_rpow n0.le h (by linarith)
    rw [show 1-t = -(t-1) by ring,Real.rpow_neg n0.le,show t = (t-1)+1 by ring,Real.rpow_add y0,Real.rpow_one,add_sub_cancel_right,
      ← mul_assoc]
    have : 1 ≤ ((n:ℝ)^(t-1))⁻¹*yy u^(t-1) := by
      rw [inv_mul_eq_div]; exact (one_le_div (by positivity)).2 a
    have := mul_le_mul_of_nonneg_right this y0.le
    unfold yy at this ⊢; linarith
  · have : 0 ≤ (n:ℝ)^(1-t)*yy u^t := by positivity
    unfold yy at h; linarith

/-- **Step 3**: the upper bound for the power sums. -/
theorem PS_up (hr : 1 < r) (ht : 1 ≤ t) (h : FF t < r*Real.log 3) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → PS m r n ≤ C*(n:ℝ)^(1-t) := by
  obtain ⟨b,b1,b2⟩ := exists_between h
  obtain ⟨C,hC,H⟩ := MM_up ht b1
  have c1 := ce_pos hr
  have c2 := cl_pos hr
  set q : ℝ := (1/3)^r*Real.exp b with hq
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := by
    rw [hq,Real.rpow_def_of_pos (by norm_num),← Real.exp_add,Real.exp_lt_one_iff,one_div,Real.log_inv]; linarith
  set D := (ce r+2*cl r)*((2*2^t)^4*C) with hD
  have D0 : 0 < D := by positivity
  refine ⟨D*(1-q)⁻¹,mul_pos D0 (inv_pos.2 (by linarith)),fun n hn => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine hasSum_le (fun k => ?_) (formula_51 hr n) ((hasSum_geometric_of_lt_one q0.le q1).mul_left (D*(n:ℝ)^(1-t))) |>.trans (le_of_eq (by ring))
  have g (a : Option Bool) : Gn n a k ≤ (n:ℝ)^(1-t)*((2*2^t)^4*(C*Real.exp (k*b))) := by
    refine (Sw_mono k fun p _ => pp_up ht hn _).trans ?_
    rw [Sw_mul,← YY_eq]
    exact mul_le_mul_of_nonneg_left ((YY_le (by linarith) a k).trans (mul_le_mul_of_nonneg_left (H k) (by positivity))) (by positivity)
  have e : D*(n:ℝ)^(1-t)*q^k = ((1/3:ℝ)^r)^k*((ce r+2*cl r)*((n:ℝ)^(1-t)*((2*2^t)^4*(C*Real.exp (k*b))))) := by
    rw [hq,mul_pow,← Real.exp_nat_mul,hD]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left (g none) c1.le
  have := mul_le_mul_of_nonneg_left (add_le_add (g (some true)) (g (some false))) c2.le
  linarith

/-- The descendants of a word of the tree have power sums at most a constant times its own power times M_k. -/
lemma desc (ht : 1 ≤ t) {u : List Bool} (h : Pad u) (k : ℕ) :
    Sw k (fun p => yy (Jt u p)^t) ≤ 2^t*yy u^t*MM k t := by
  obtain ⟨A,B,h,a,b⟩ := h
  obtain ⟨A1,A2,rfl,a2⟩ : ∃ A1 A2, A = A1 ++ A2 ∧ A2.length = 3 :=
    ⟨A.take (A.length-3),A.drop (A.length-3),(List.take_append_drop _ _).symm,by rw [List.length_drop]; omega⟩
  obtain ⟨B1,B2,rfl,b2⟩ : ∃ B1 B2, B = B1 ++ B2 ∧ B1.length = 3 :=
    ⟨B.take 3,B.drop 3,(List.take_append_drop _ _).symm,by rw [List.length_take]; omega⟩
  have h' : DB.Smooth (A2 ++ u ++ B1) := DB.smooth_infix ⟨A1,B2,by simp⟩ h
  have x := (tree_up (pow_mono (t := t) (by linarith)) k A2 u B1 h' a2.ge b2.ge).trans (word_pow ht k _)
  refine le_trans (le_of_eq (Sw_congr k fun p _ => by unfold yy; push_cast; rfl)) (x.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (MM_pos (by linarith) k).le
  rw [← Real.mul_rpow (by norm_num) (yy_pos u).le]
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
  simp only [List.length_append,a2,b2]; unfold yy; push_cast
  linarith [Nat.cast_nonneg (α := ℝ) u.length]

/-- The power sum over the words of generation j below u whose size lies between X and 2X. -/
noncomputable def band (t X : ℝ) (u : List Bool) (j : ℕ) : ℝ :=
  Sw j fun p => open Classical in if X ≤ yy (Jt u p) ∧ yy (Jt u p) ≤ 2*X then yy (Jt u p)^t else 0

lemma band_nonneg (t X : ℝ) (u : List Bool) (j : ℕ) : 0 ≤ band t X u j := Sw_nonneg (fun p => by
  split_ifs
  · exact Real.rpow_nonneg (yy_pos _).le _
  · exact le_rfl) j

/-- **First passage**: every long path crosses the band [X, 2X], and the rest of it is controlled by M. -/
lemma passage (ht : 1 ≤ t) (X : ℝ) : ∀ (K : ℕ) (u : List Bool), Pad u → yy u ≤ 2*X → X ≤ (4/3)^K*yy u →
    Sw K (fun p => yy (Jt u p)^t) ≤ 2^t*∑ j ∈ Finset.range (K+1), MM (K-j) t*band t X u j := fun K => by
  have t0 : 0 ≤ t := by linarith
  have big (K : ℕ) (u : List Bool) (h : Pad u) (a : X ≤ yy u) (b : yy u ≤ 2*X) :
      Sw K (fun p => yy (Jt u p)^t) ≤ 2^t*∑ j ∈ Finset.range (K+1), MM (K-j) t*band t X u j := by
    refine (desc ht h K).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : band t X u 0 = yy u^t := ite_eq_left ⟨a,b⟩
    have := Finset.single_le_sum (f := fun j => MM (K-j) t*band t X u j)
      (fun j _ => mul_nonneg (MM_pos t0 _).le (band_nonneg t X u j)) (Finset.mem_range.2 (Nat.succ_pos K))
    rw [e,Nat.sub_zero] at this
    linarith
  induction K with
  | zero => exact fun u h b a => big 0 u h (by simpa using a) b
  | succ K ih =>
    intro u h b a
    by_cases c : X ≤ yy u
    · exact big _ u h c b
    have s (e : Bool) := ih (Pd e u) (h.step e) (by linarith [(yy_step h e).2]) (a.trans (by
      rw [pow_succ,mul_assoc]; exact mul_le_mul_of_nonneg_left (yy_step h e).1 (by positivity)))
    rw [Sw_end]
    simp only [Jt_end]
    refine (add_le_add (s true) (s false)).trans ?_
    rw [← mul_add,← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_range_succ' _ (K+1)]
    have z := mul_nonneg (MM_pos t0 (K+1-0)).le (band_nonneg t X u 0)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (le_add_of_nonneg_right z)
    have e : band t X u (j+1) = band t X (Pd true u) j+band t X (Pd false u) j := by
      unfold band; rw [Sw_end]; simp only [Jt_end]
    rw [e,Nat.add_sub_add_right]; ring

lemma pp_low (hn : 6 ≤ n) (ht : 1 ≤ t) (u : List Bool) :
    1/4*(4*(n:ℝ))^(1-t)*(open Classical in if 2*(n:ℝ) ≤ yy u ∧ yy u ≤ 2*(2*n) then yy u^t else 0) ≤ pp n u := by
  split_ifs with h
  · have n0 : (6:ℝ) ≤ n := by exact_mod_cast hn
    have y0 := yy_pos u
    have a : (4*(n:ℝ))^(1-t) ≤ yy u^(1-t) := Real.rpow_le_rpow_of_nonpos y0 (by linarith [h.2]) (by linarith)
    have b : yy u^(1-t)*yy u^t = yy u := by rw [← Real.rpow_add y0]; simp
    have c := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg y0.le t)
    refine le_trans ?_ (le_max_left _ _)
    have : yy u/4 ≤ (u.length:ℝ)+1-n := by have := h.1; unfold yy at this ⊢; linarith
    linarith
  · rw [mul_zero]; exact pp_nonneg _ _

/-- **Step 4**: the lower bound for the power sums at the critical exponent. -/
theorem PS_low (hr : 1 < r) (ht : 1 ≤ t) (h : FF t = r*Real.log 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ n : ℕ, 6 ≤ n → ∀ K : ℕ, 2*(n:ℝ) ≤ (4/3)^K → c*(n:ℝ)^(1-t)*Real.exp (-(K*ε)) ≤ PS m r n := by
  obtain ⟨C,hC,H⟩ := MM_up ht (show FF t < FF t+ε by linarith)
  have c1 := ce_pos hr
  have c2 := cl_pos hr
  set w : ℝ := (1/3)^r with hw
  have w0 : 0 < w := by positivity
  have we (j : ℕ) : w^j = Real.exp (-(j*FF t)) := by
    rw [hw,Real.rpow_def_of_pos (by norm_num),← Real.exp_nat_mul,one_div,Real.log_inv,h]; ring_nf
  refine ⟨cl r*(1/4*4^(1-t))*(2^t*C)⁻¹,by positivity,fun n hn K hK => ?_⟩
  have n0 : (6:ℝ) ≤ n := by exact_mod_cast hn
  set u := rt (some true)
  have yu : yy u = 5 := by unfold yy; norm_num [u,rt]
  have P := passage ht (2*(n:ℝ)) K u (pad_rt _) (by rw [yu]; linarith) (hK.trans (by
    rw [yu]; exact le_mul_of_one_le_right (by positivity) (by norm_num)))
  have low : Real.exp (K*FF t) ≤ Sw K fun p => yy (Jt u p)^t := (FF_le ht K).trans (YY_ge (by linarith) K)
  -- the bands carry enough mass
  have B : Real.exp (-(K*ε)) ≤ 2^t*C*∑ j ∈ Finset.range (K+1), w^j*band t (2*n) u j := by
    have x : Real.exp (K*FF t) ≤ 2^t*∑ j ∈ Finset.range (K+1), C*Real.exp (K*(FF t+ε))*(w^j*band t (2*n) u j) := by
      refine (low.trans P).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity))
      have b0 := band_nonneg t (2*n) u j
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((H (K-j)).trans ?_) b0
      rw [mul_assoc,we,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      rw [Nat.cast_sub (by have := Finset.mem_range.1 hj; omega)]
      have : 0 ≤ (j:ℝ)*ε := by positivity
      linarith
    rw [← Finset.mul_sum] at x
    have y := mul_le_mul_of_nonneg_left x (Real.exp_pos (-(K*(FF t+ε)))).le
    rw [← Real.exp_add,show -(K*(FF t+ε))+K*FF t = -(K*ε) by ring] at y
    refine y.trans (le_of_eq ?_)
    have : Real.exp (-(K*(FF t+ε)))*Real.exp (K*(FF t+ε)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (2^t*C*∑ j ∈ Finset.range (K+1), w^j*band t (2*n) u j)*this
  have G : ∑ j ∈ Finset.range (K+1), cl r*(1/4*(4*(n:ℝ))^(1-t))*(w^j*band t (2*n) u j) ≤ PS m r n := by
    have H := formula_51 hr n
    have gn (a : Option Bool) (j : ℕ) : 0 ≤ Gn n a j := Sw_nonneg (fun _ => pp_nonneg _ _) j
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_le_hasSum (Finset.range (K+1)) (fun j _ =>
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg c1.le (gn _ _)) (mul_nonneg c2.le (add_nonneg (gn _ _) (gn _ _))))) H)
    have g : 1/4*(4*(n:ℝ))^(1-t)*band t (2*n) u j ≤ Gn n (some true) j := by
      rw [band,← Sw_mul]; exact Sw_mono j fun p _ => pp_low hn ht _
    have g1 := mul_le_mul_of_nonneg_left g c2.le
    have g2 := mul_nonneg c1.le (gn none j)
    have g3 := mul_nonneg c2.le (gn (some false) j)
    have := mul_le_mul_of_nonneg_left (show cl r*(1/4*(4*(n:ℝ))^(1-t)*band t (2*n) u j) ≤
      ce r*Gn n none j+cl r*(Gn n (some true) j+Gn n (some false) j) by linarith) (show 0 ≤ w^j by positivity)
    refine le_trans (le_of_eq (by ring)) this
  refine le_trans ?_ G
  rw [← Finset.mul_sum,Real.mul_rpow (by norm_num) (by linarith)]
  have y := mul_le_mul_of_nonneg_left B (show 0 ≤ cl r*(1/4*4^(1-t))*(2^t*C)⁻¹*(n:ℝ)^(1-t) by positivity)
  refine le_trans (le_of_eq (by ring)) (y.trans (le_of_eq ?_))
  have : (2^t*C)⁻¹*(2^t*C) = 1 := inv_mul_cancel₀ (by positivity)
  linear_combination (cl r*(1/4*4^(1-t))*(n:ℝ)^(1-t)*∑ j ∈ Finset.range (K+1), w^j*band t (2*n) u j)*this

end Kol.Dk
#print axioms Kol.Dk.PS_up
#print axioms Kol.Dk.PS_low
