import DkThmB
import DkWindow
import DkHell

/-! dekking-law, Theorem B: statement. -/
namespace Kol.Dk
open Kol.CX Kol.TT Kol.TZ Kol.FG Kol.FL Kol.DZ.Ray MeasureTheory Filter Topology
variable {r s : ℝ} {k n : ℕ}

/-- **Theorem B, the power sums**: S_r(n) = n^(-s+o(1)), where Λ(s) = (r-1) log 3. -/
theorem theorem_B (hr : 1 < r) (hs : 0 < s) (e : Lam s = (r-1)*Real.log 3) :
    Tendsto (fun n : ℕ => Real.log (PS m r n)/Real.log n) atTop (𝓝 (-s)) := by
  have F : FF (1+s) = r*Real.log 3 := by unfold Lam at e; linarith
  have l43 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have L : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Z (x y : ℝ) : Tendsto (fun n : ℕ => x/Real.log n+y) atTop (𝓝 y) := by
    simpa using (L.const_div_atTop x).add_const y
  have key {ε : ℝ} (hε : 0 < ε) : ∃ c > 0, ∀ n : ℕ, 6 ≤ n → ∀ K : ℕ, 2*(n:ℝ) ≤ (4/3)^K →
      c*(n:ℝ)^(-s)*Real.exp (-(K*ε)) ≤ PS m r n := by
    have := PS_low hr (by linarith : 1 ≤ 1+s) F hε
    rwa [show 1-(1+s) = -s by ring] at this
  have pos (n : ℕ) (hn : 6 ≤ n) : 0 < PS m r n := by
    obtain ⟨c,hc,H⟩ := key one_pos
    obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2*(n:ℝ)) (by norm_num : (1:ℝ) < 4/3)
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact lt_of_lt_of_le (by positivity) (H n hn K hK.le)
  refine tendsto_order.2 ⟨fun a ha => ?_,fun a ha => ?_⟩
  · set δ := (-s-a)/2 with hδ
    have d0 : 0 < δ := by linarith
    obtain ⟨c,hc,H⟩ := key (ε := δ*Real.log (4/3)) (by positivity)
    filter_upwards [(Z (Real.log c-δ*Real.log 2-δ*Real.log (4/3)) (-s-δ)).eventually (lt_mem_nhds (show a < -s-δ by linarith)),
      eventually_ge_atTop 6] with n h hn
    refine h.trans_le ?_
    have n6 : (6:ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0:ℝ) < n := by linarith
    have l0 : 0 < Real.log n := Real.log_pos (by linarith)
    set K := ⌈Real.log (2*n)/Real.log (4/3)⌉₊
    have k1 : Real.log (2*n) ≤ K*Real.log (4/3) := (div_le_iff₀ l43).1 (Nat.le_ceil _)
    have k2 : (K:ℝ)*Real.log (4/3) ≤ Real.log (2*n)+Real.log (4/3) := by
      have := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*n)) l43.le)).le
      have := mul_le_mul_of_nonneg_right this l43.le
      rwa [add_mul,div_mul_cancel₀ _ l43.ne',one_mul] at this
    have q := H n hn K (by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]; exact k1)
    have q := Real.log_le_log (by positivity) q
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),Real.log_exp,Real.log_rpow n0] at q
    rw [Real.log_mul (by norm_num) n0.ne'] at k2
    have k3 := mul_le_mul_of_nonneg_left k2 d0.le
    rw [div_add' _ _ _ l0.ne']
    refine div_le_div_of_nonneg_right ?_ l0.le
    linarith
  · obtain ⟨u,u1,u2⟩ := exists_between (show max 0 (-a) < s from max_lt hs (by linarith))
    have u0 : 0 < u := (le_max_left _ _).trans_lt u1
    have u3 : -a < u := (le_max_right _ _).trans_lt u1
    have := Lam_strict (show u ∈ Set.Ici 0 from u0.le) (show s ∈ Set.Ici 0 from hs.le) u2
    obtain ⟨C,hC,H⟩ := PS_up hr (by linarith : 1 ≤ 1+u) (by unfold Lam at this; linarith)
    filter_upwards [(Z (Real.log C) (-u)).eventually (gt_mem_nhds (show -u < a by linarith)),
      eventually_ge_atTop 6] with n h hn
    refine lt_of_le_of_lt ?_ h
    have n6 : (6:ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0:ℝ) < n := by linarith
    have l0 : 0 < Real.log n := Real.log_pos (by linarith)
    have q := Real.log_le_log (pos n hn) (H n (by omega))
    rw [Real.log_mul hC.ne' (by positivity),Real.log_rpow n0] at q
    rw [div_add' _ _ _ l0.ne']
    refine div_le_div_of_nonneg_right ?_ l0.le
    linarith

/-- **Step 5**, Jensen: Λ(s) ≥ sγ. -/
theorem Lam_ge (hs : 0 ≤ s) : s*gam ≤ Lam s := by
  refine le_of_tendsto_of_tendsto' (growth_mean.const_mul s) (Lam_lim hs) fun k => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have b : ∀ᵐ x ∂nu, 1 ≤ ln k x ∧ Real.log (ln k x) ≤ k*Real.log 2 := by
    filter_upwards [ae_Xs nu_mem] with x hx
    exact ⟨one_le_ln k hx,(log_ln_bounds k hx).2⟩
  have i1 : Integrable (fun x => Real.log (ln k x)) nu := by
    refine Integrable.of_bound (measurable_ln k).log.aestronglyMeasurable (k*Real.log 2) ?_
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx.1)]; exact hx.2
  have i2 : Integrable (fun x => ln k x^s) nu := by
    refine Integrable.of_bound ((measurable_ln k).pow_const s).aestronglyMeasurable (Real.exp (s*(k*Real.log 2))) ?_
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (by have := hx.1; positivity),Real.rpow_def_of_pos (by linarith [hx.1]),mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx.2 hs)
  have p : 1 ≤ ∫ x, ln k x^s ∂nu := by
    have := integral_mono_ae (integrable_const (1:ℝ)) i2 (by
      filter_upwards [b] with x hx; exact Real.one_le_rpow hx.1 hs)
    simpa using this
  set E := ∫ x, ln k x^s ∂nu
  have q := integral_mono_ae (i1.const_mul s) ((i2.div_const E).add (integrable_const (Real.log E-1))) (by
    filter_upwards [b] with x hx
    have l := Real.log_le_sub_one_of_pos (show 0 < ln k x^s/E by have := hx.1; positivity)
    rw [Real.log_div (by have := hx.1; positivity) (by positivity),Real.log_rpow (by linarith [hx.1])] at l
    change s*Real.log (ln k x) ≤ ln k x^s/E+(Real.log E-1)
    linarith)
  have e : ∫ x, (ln k x^s/E+(Real.log E-1)) ∂nu = 1+(Real.log E-1) := by
    rw [integral_add (i2.div_const E) (integrable_const _),integral_div,div_self (by positivity)]
    simp
  have q := q.trans_eq e
  rw [integral_const_mul] at q
  linarith

/-- **Step 5**: Λ against the largest rate λ₊. -/
theorem Lam_lamP (hs : 0 ≤ s) : Lam s ≤ s*Real.log lamP ∧ (1+s)*Real.log lamP-Real.log 3 ≤ Lam s := by
  have r := rate_bounds.2.2.1
  have l0 : 0 < lamP := by linarith
  have lp0 (k : ℕ) : (0:ℝ) < lp k := (pow_pos l0 k).trans_le (lamP_pow_le k)
  have T : Tendsto (fun k : ℕ => Real.log (lp k)/k) atTop (𝓝 (Real.log lamP)) := by
    refine ((Real.continuousAt_log l0.ne').tendsto.comp tendsto_lp).congr fun k => ?_
    rw [Function.comp_apply,Real.log_rpow (lp0 k)]; ring
  have one : FF 1 = Real.log 3 := by have := Lam_zero; unfold Lam at this; rw [add_zero] at this; linarith
  constructor
  · have U := (T.const_mul s).add (tendsto_FF le_rfl)
    rw [one] at U
    have := le_of_tendsto_of_tendsto' (tendsto_FF (by linarith : 1 ≤ 1+s)) U fun k => ?_
    · unfold Lam; linarith
    rw [← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_rpow (lp0 k),← Real.log_mul (Real.rpow_pos_of_pos (lp0 k) _).ne' (MM_pos zero_le_one k).ne']
    refine Real.log_le_log (MM_pos (by linarith) k) ?_
    rw [MM,MM,← Sw_mul]
    refine Sw_mono k fun p hp => ?_
    have w := one_le_W p
    rw [add_comm,Real.rpow_add (by linarith)]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) ?_ hs) (by positivity)
    have := le_lp p
    rw [hp] at this
    exact_mod_cast this
  · have := le_of_tendsto_of_tendsto' (T.const_mul (1+s)) (tendsto_FF (by linarith : 1 ≤ 1+s)) fun k => ?_
    · unfold Lam; linarith
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Real.log_rpow (lp0 k)]
    refine Real.log_le_log (Real.rpow_pos_of_pos (lp0 k) _) ?_
    obtain ⟨p,hp,h⟩ := lp_mem k
    rw [← h,← hp]
    have g := part_le p (f := fun p => ((W true p).length:ℝ)^(1+s)) (fun _ => by positivity) 0
    rw [zero_add] at g
    change ((W true (p ++ [])).length:ℝ)^(1+s) ≤ _ at g
    rwa [List.append_nil] at g

lemma log79 : 2.4017*Real.log (79/50) ≤ Real.log 3 := by
  have a := Real.log_div_le_sum_range_add (x := 2/77) (by norm_num) (by norm_num) 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at a
  norm_num at a
  have b : Real.log (79/50) = Real.log 3-Real.log 2+Real.log (79/75) := by
    rw [← Real.log_div (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := Real.log_two_gt_d9; have := Real.log_three_lt_d9; have := Real.log_three_gt_d9
  rw [b]; linarith

/-- **Theorem B, the bounds**: 2.4017 ≤ s(r)/(r-1) ≤ log 3/γ. -/
theorem theorem_B_bounds (hr : 1 < r) (hs : 0 < s) (e : Lam s = (r-1)*Real.log 3) :
    2.4017 ≤ s/(r-1) ∧ s/(r-1) ≤ Real.log 3/gam := by
  have r0 : 0 < r-1 := by linarith
  have rb := rate_bounds
  have a := (Lam_lamP hs.le).1
  have b := Lam_ge hs.le
  have c : Real.log lamP ≤ Real.log (79/50) := Real.log_le_log (by linarith [rb.2.2.1]) rb.2.2.2
  have d := mul_le_mul_of_nonneg_left c hs.le
  have l0 : 0 < Real.log (79/50) := Real.log_pos (by norm_num)
  constructor
  · rw [le_div_iff₀ r0]
    refine le_of_mul_le_mul_right ?_ l0
    have := mul_le_mul_of_nonneg_left log79 r0.le
    linarith
  · rw [div_le_div_iff₀ r0 gam_pos]; linarith

/-- **Theorem B, the equality case**: s(r) = (r-1) log 3/log(3/2) for all r > 1 exactly when λ₊ = 3/2. -/
theorem theorem_B_iff : (∀ r s : ℝ, 1 < r → 0 < s → Lam s = (r-1)*Real.log 3 → s = (r-1)*Real.log 3/Real.log (3/2)) ↔
    lamP = 3/2 := by
  have l0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have rb := rate_bounds.2.2.1
  constructor
  · intro H
    refine le_antisymm ?_ rb
    rw [← Real.log_le_log_iff (by linarith) (by norm_num)]
    by_contra h
    push Not at h
    set d := Real.log lamP-Real.log (3/2) with hd
    have d0 : 0 < d := by linarith
    set s := Real.log 3/d with hs
    have s0 : 0 < s := div_pos l3 d0
    have p : 0 < Lam s := by have := Lam_strict (Set.mem_Ici.2 le_rfl) (show s ∈ Set.Ici 0 from s0.le) s0; rwa [Lam_zero] at this
    have q := H (1+Lam s/Real.log 3) s (by linarith [div_pos p l3]) s0 (by field_simp; ring)
    have q : s*Real.log (3/2) = Lam s := by
      rw [eq_div_iff l0.ne'] at q; rw [q]; field_simp; ring
    have b := (Lam_lamP s0.le).2
    have c : s*d = Real.log 3 := div_mul_cancel₀ _ d0.ne'
    have : s*Real.log lamP = s*d+s*Real.log (3/2) := by rw [hd]; ring
    linarith
  · intro h r s hr hs e
    have a := (Lam_lamP hs.le).1
    have b := (mul_le_mul_of_nonneg_left gam_ge hs.le).trans (Lam_ge hs.le)
    rw [h] at a
    rw [eq_div_iff l0.ne',← e]; exact le_antisymm b a

end Kol.Dk
#print axioms Kol.Dk.theorem_B
#print axioms Kol.Dk.theorem_B_bounds
#print axioms Kol.Dk.theorem_B_iff
