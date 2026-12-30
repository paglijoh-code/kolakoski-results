import DensityRun.Main
import OmFive

/-! structure/one-mean, Remark 8.1: the size of the cap. The density bound that is used here is
computer-assisted (density/density-bound), so the last three theorems trust the compiler. -/
namespace Kol.Om
open Kol.Rm Filter Topology
variable {t a b : ℝ}

lemma N_rat (k : ℕ) : (Tr.N (k+1):ℝ) = Tr.N k*(1+DB.q (Tr.N k)) := by
  have h := Tr.P_dd (Tr.N k)
  have e : Tr.N (k+1) = P (Tr.N k) := Function.iterate_succ_apply' P k 2
  have n := N_pos' k
  have p : ((pre (Tr.N k)).length:ℝ) = Tr.N k := by rw [length_pre]
  have s : (d (seg 0 (Tr.N k)):ℝ) = d (pre (Tr.N k)) := rfl
  unfold Tr.dd at h
  rw [s] at h
  rw [e,DB.q]
  field_simp
  linarith

lemma N_lim : Tendsto Tr.N atTop atTop :=
  tendsto_atTop_mono (fun k => (by have := Tr.N_big k; omega : k ≤ Tr.N k)) tendsto_id

lemma rate_low (a1 : 1 < a) (h : ∀ᶠ N : ℕ in atTop, a-1 ≤ DB.q N) {a' : ℝ} (a0 : 1 < a') (ha : a' < a) :
    ∀ᶠ k : ℕ in atTop, k*Real.log a' ≤ Real.log (Tr.N k) := by
  obtain ⟨k0,h⟩ := eventually_atTop.1 (N_lim.eventually h)
  have g : ∀ s, a^s ≤ (Tr.N (k0+s):ℝ) := by
    intro s
    induction s with
    | zero =>
      rw [pow_zero,Nat.add_zero]; exact_mod_cast (by have := Tr.N_big k0; omega : 1 ≤ Tr.N k0)
    | succ s ih =>
      rw [← add_assoc,N_rat,pow_succ]
      exact mul_le_mul ih (by linarith [h (k0+s) (Nat.le_add_right _ _)]) (by linarith) (N_pos' _).le
  have l0 : 0 < Real.log a := Real.log_pos a1
  have l1 : Real.log a' < Real.log a := Real.log_lt_log (by linarith) ha
  filter_upwards [eventually_ge_atTop k0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (k0*Real.log a/(Real.log a-Real.log a'))] with k hk hk'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_le_iff₀ (by linarith)] at hk'
  have := Real.log_le_log (by positivity) (g s)
  rw [Real.log_pow] at this
  push_cast at hk' ⊢; linarith

lemma rate_up (b1 : 1 < b) (h : ∀ᶠ N : ℕ in atTop, DB.q N ≤ b-1) {b' : ℝ} (hb : b < b') :
    ∀ᶠ k : ℕ in atTop, Real.log (Tr.N k) ≤ k*Real.log b' := by
  obtain ⟨k0,h⟩ := eventually_atTop.1 (N_lim.eventually h)
  have g : ∀ s, (Tr.N (k0+s):ℝ) ≤ b^s*Tr.N k0 := by
    intro s
    induction s with
    | zero => rw [pow_zero,one_mul,Nat.add_zero]
    | succ s ih =>
      rw [← add_assoc,N_rat,pow_succ]
      have := mul_le_mul_of_nonneg_left (h (k0+s) (Nat.le_add_right _ _)) (N_pos' (k0+s)).le
      have := mul_le_mul_of_nonneg_right ih (show 0 ≤ b by linarith)
      linarith
  have l0 : 0 < Real.log b := Real.log_pos b1
  have l1 : Real.log b < Real.log b' := Real.log_lt_log (by linarith) hb
  filter_upwards [eventually_ge_atTop k0,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (Real.log (Tr.N k0)/(Real.log b'-Real.log b))] with k hk hk'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [div_le_iff₀ (by linarith)] at hk'
  have := Real.log_le_log (N_pos' _) (g s)
  rw [Real.log_mul (by positivity) (N_pos' _).ne',Real.log_pow] at this
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k0) l0.le
  push_cast at hk' ⊢; linarith

/-- log N_k/k lies between log 1.499974 and log 1.500026 for large k. -/
theorem log_rate : ∀ᶠ k : ℕ in atTop, k*Real.log 1.499974 ≤ Real.log (Tr.N k) ∧
    Real.log (Tr.N k) ≤ k*Real.log 1.500026 := by
  have h := DS.density_bound (show (0:ℝ) < 1e-7 by norm_num)
  exact (rate_low (a := 1.4999749) (by norm_num) (h.mono fun N hN => by linarith [hN.1]) (by norm_num) (by norm_num)).and
    (rate_up (b := 1.5000251) (by norm_num) (h.mono fun N hN => by linarith [hN.2]) (by norm_num))

lemma root_iff {x r : ℝ} {k : ℕ} (hk : 0 < k) (x0 : 0 < x) (r0 : 0 < r) :
    (r ≤ x^(1/(k:ℝ)) ↔ k*Real.log r ≤ Real.log x) ∧ (x^(1/(k:ℝ)) ≤ r ↔ Real.log x ≤ k*Real.log r) := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [← Real.log_le_log_iff r0 (by positivity),← Real.log_le_log_iff (by positivity) r0,Real.log_rpow x0,
    one_div_mul_eq_div,le_div_iff₀ k0,div_le_iff₀ k0,mul_comm (Real.log r)]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- **Remark 8.1**: N_k^{1/k} lies in [1.49997, 1.50003] for large k. -/
theorem remark_eight : ∀ᶠ k : ℕ in atTop, 1.49997 ≤ (Tr.N k:ℝ)^(1/(k:ℝ)) ∧ (Tr.N k:ℝ)^(1/(k:ℝ)) ≤ 1.50003 := by
  filter_upwards [log_rate,eventually_gt_atTop 0] with k h k0
  have kr : (0:ℝ) ≤ k := Nat.cast_nonneg _
  rw [(root_iff k0 (N_pos' k) (by norm_num)).1,(root_iff k0 (N_pos' k) (by norm_num)).2]
  have a := Real.log_le_log (show (0:ℝ) < 1.49997 by norm_num) (show (1.49997:ℝ) ≤ 1.499974 by norm_num)
  have b := Real.log_le_log (show (0:ℝ) < 1.500026 by norm_num) (show (1.500026:ℝ) ≤ 1.50003 by norm_num)
  exact ⟨(mul_le_mul_of_nonneg_left a kr).trans h.1,h.2.trans (mul_le_mul_of_nonneg_left b kr)⟩

/-- The probability in Theorem 5(b) is about (2/3)^k: its k-th root lies in [0.66665, 0.66668] for large k. -/
theorem remark_eight' (h : Lit) (t0 : 0 < t) (t1 : t < 2/3) :
    ∀ᶠ k : ℕ in atTop, 0.66665 ≤ Su k t^(1/(k:ℝ)) ∧ Su k t^(1/(k:ℝ)) ≤ 0.66668 := by
  have lim := five_b h t0 t1
  set u := Real.log 1.499974 with hu
  set v := Real.log 1.500026 with hv
  have u0 : 0 < u := Real.log_pos (by norm_num)
  have v0 : 0 < v := Real.log_pos (by norm_num)
  have e1 : v < -Real.log 0.66665 := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have e2 : -Real.log 0.66668 < u := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have e3 : 0 < -Real.log 0.66668 := by rw [← Real.log_inv]; exact Real.log_pos (by norm_num)
  set p := -Real.log 0.66665 with hp
  set q := -Real.log 0.66668 with hq
  have c1 := lim.eventually (lt_mem_nhds (show -(p/v) < -1 by
    rw [neg_lt_neg_iff,lt_div_iff₀ v0]; linarith))
  have c2 := lim.eventually (gt_mem_nhds (show -1 < -(q/u) by
    rw [neg_lt_neg_iff,div_lt_one u0]; exact e2))
  filter_upwards [log_rate,eventually_gt_atTop 1,c1,c2] with k h k1 h1 h2
  have k0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have n0 : 0 < Real.log (Tr.N k) := lt_of_lt_of_le (by positivity) h.1
  have s0 : 0 < Su k t := by
    have nn : 0 ≤ Su k t := Real.iSup_nonneg fun p => Pr_nonneg _ _ _ _
    rcases nn.lt_or_eq with g | g
    · exact g
    · rw [← g,Real.log_zero,zero_div] at h2
      have : 0 < q/u := by positivity
      linarith
  rw [lt_div_iff₀ n0] at h1
  rw [div_lt_iff₀ n0] at h2
  rw [(root_iff (by omega) s0 (by norm_num)).1,(root_iff (by omega) s0 (by norm_num)).2]
  have a1 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ p/v from div_nonneg (by linarith) v0.le)
  have a2 := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ q/u by positivity)
  have b1 : p/v*(k*v) = k*p := by field_simp
  have b2 : q/u*(k*u) = k*q := by field_simp
  rw [b1] at a1
  rw [b2] at a2
  have r1 : Real.log 0.66665 = -p := by rw [hp,neg_neg]
  have r2 : Real.log 0.66668 = -q := by rw [hq,neg_neg]
  rw [r1,r2]
  constructor <;> linarith

end Kol.Om
