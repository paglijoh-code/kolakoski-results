import CrForm

/-! critical-order, Theorem 3: the exact formula for the block entropy, and the limits of K_a(n). -/
namespace Kol.Cr
open Kol.CX Kol.Dk Filter Topology Finset
variable {t w u : List Bool} {k n f g j : ℕ} {N : ℝ} {F : ℕ → List Bool → ℝ}

/-- E φ(X_{j+1}) for the chain with root a. -/
noncomputable def Ep (a : Option Bool) (j : ℕ) : ℝ := Ew Pd j (fun u => ph (Xx (rt a) j u)) (rt a)

lemma up_mono {M N : ℝ} (h : M ≤ N) (w : List Bool) (c : Up N w) : Up M w := h.trans c

/-- **Theorem 3**, K_a(n) is nondecreasing in n. -/
theorem KK_mono (a : Option Bool) : Monotone (KK a) := fun m n h =>
  St_later (ph_sub (rt a)) (up_mono (by have : (m:ℝ) ≤ n := by exact_mod_cast h
                                        linarith)) h 0 _

lemma KK_le (a : Option Bool) (n : ℕ) : KK a n ≤ Ep a n := by
  have := St_later (P := Up ((n:ℝ)+3)) (Q := fun _ => False) (ph_sub (rt a)) (fun _ h => h.elim)
    (le_refl n) 0 (rt a)
  rwa [St_never,zero_add] at this

lemma St_early : ∀ (f j : ℕ) (w : List Bool), zz w*2^f < N → St (Up N) F f j w = Ew Pd f (F (j+f)) w
  | 0,_,_,_ => rfl
  | f+1,j,w,h => by
    have p := zz_pos w
    have c : ¬ Up N w := not_le.2 (lt_of_le_of_lt
      (le_mul_of_one_le_right p.le (one_le_pow₀ (by norm_num))) h)
    have s (e : Bool) := St_early f (j+1) (Pd e w) (lt_of_le_of_lt (by
      have := zz_lt (Pd e w); rw [yy_Pd] at this
      rw [pow_succ]; nlinarith [show (0:ℝ) < 2^f by positivity]) h)
    rw [St_go c,s,s,Ew,show j+1+f = j+(f+1) by ring]

lemma le_KK (a : Option Bool) (j : ℕ) : ∃ n, Ep a j ≤ KK a n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (zz (rt a)*2^j)
  refine ⟨max n j,?_⟩
  have c : zz (rt a)*2^j < ((max n j : ℕ):ℝ)+3 := by
    have : (n:ℝ) ≤ (max n j : ℕ) := by exact_mod_cast le_max_left n j
    linarith
  have e := St_early (F := fun j u => ph (Xx (rt a) j u)) j 0 (rt a) c
  rw [zero_add] at e
  unfold Ep; rw [← e]
  exact St_later (ph_sub (rt a)) (fun _ h => h) (le_max_right n j) 0 _

/-- **Theorem 3**, K_a(n) tends to K_a(∞), the supremum of E φ(X_j) over j ≥ 1. -/
theorem KK_lim (a : Option Bool) :
    Tendsto (fun n => (KK a n:EReal)) atTop (𝓝 (⨆ j, (Ep a j:EReal))) := by
  have m : Monotone fun n => (KK a n:EReal) := fun _ _ h => EReal.coe_le_coe_iff.2 (KK_mono a h)
  have := tendsto_atTop_iSup m
  convert this using 2
  refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun n => ?_)
  · obtain ⟨n,h⟩ := le_KK a j
    exact (EReal.coe_le_coe_iff.2 h).trans (le_iSup (fun n => (KK a n:EReal)) n)
  · exact (EReal.coe_le_coe_iff.2 (KK_le a n)).trans (le_iSup (fun j => (Ep a j:EReal)) n)

lemma Ep_nonneg (a : Option Bool) (j : ℕ) : 0 ≤ Ep a j := by
  have := St_sub (P := fun _ => False) (ph_sub (rt a)) j 0 (rt a)
  rw [St_never,zero_add,Xx_root,ph,Real.log_one,mul_zero] at this
  exact this

lemma KK_nonneg (a : Option Bool) (n : ℕ) : 0 ≤ KK a n := by
  have := St_sub (P := Up ((n:ℝ)+3)) (ph_sub (rt a)) n 0 (rt a)
  rw [Xx_root,ph,Real.log_one,mul_zero] at this
  exact this

/-! ### Constants -/

lemma mm_none : mm (rt none) = 4 := by norm_num [mm,zz,rt]
lemma mm_one : mm (rt (some false)) = 14/3 := by norm_num [mm,zz,rt]
lemma mm_two : mm (rt (some true)) = 16/3 := by norm_num [mm,zz,rt]

/-- Σ γ_a m_a = log 3. -/
theorem gamma_mass : ∑ a, gi a*mm (rt a) = Real.log 3 := by
  rw [Fintype.sum_option,Fintype.sum_bool,mm_none,mm_one,mm_two]; unfold gi; ring

lemma log_seven : (11*Real.log 2+9*Real.log 3)/9 < Real.log 7 ∧
    Real.log 7 < (36*Real.log 2-5*Real.log 3)/10 := by
  constructor
  · have := Real.log_lt_log (by norm_num) (show (2:ℝ)^11*3^9 < 7^9 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at this
    push_cast at this; linarith
  · have := Real.log_lt_log (by norm_num) (show (7:ℝ)^10*3^5 < 2^36 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at this
    push_cast at this; linarith

lemma log_32 : Real.log (3/2) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)

/-- The bounded term r(n) of Theorem 3. -/
noncomputable def rr (n : ℕ) : ℝ := ent n-Real.log 3/Real.log (3/2)*Real.log ((n:ℝ)+3)+
  1/Real.log (3/2)*∑ a, gi a*mm (rt a)*KK a n

/-- **Theorem 3**: H(n) = ρ log(n+3) − (1/log q) Σ γ_a m_a K_a(n) + r(n), −4.68 < r(n) < −1.14. -/
theorem theorem_three (hn : 6 ≤ n) :
    ent n = Real.log 3/Real.log (3/2)*Real.log ((n:ℝ)+3)-
      1/Real.log (3/2)*∑ a, gi a*mm (rt a)*KK a n+rr n ∧ -4.68 < rr n ∧ rr n < -1.14 := by
  refine ⟨by unfold rr; ring,?_⟩
  have n6 : (6:ℝ) ≤ n := by exact_mod_cast hn
  have c (a : Option Bool) := formula_43 (rt a) n n
    (by rcases a with _|_|_ <;> norm_num [yy,rt] <;> linarith)
    (by have := zz_pos (rt a); have := zz_ge (rt a); have := yy_ge (rt a); linarith)
  choose C h lo hi using c
  have e : ent n = ∑ a, gi a*C a := by
    have s := hasSum_sum (s := univ) fun a _ => (h a).mul_left (gi a)
    refine (entropy_generations n).unique (s.congr_fun fun k => ?_)
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  have L0 : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have g (a : Option Bool) := gi_pos a
  have r1 : Real.log (3/2)*rr n = Real.log (3/2)*(∑ a, gi a*C a)-
      Real.log 3*Real.log ((n:ℝ)+3)+∑ a, gi a*mm (rt a)*KK a n := by
    unfold rr; rw [e]; field_simp
  rw [← gamma_mass,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib] at r1
  have lo' := fun a => mul_le_mul_of_nonneg_left (lo a) (g a).le
  have hi' := fun a => mul_le_mul_of_nonneg_left (hi a) (g a).le
  have a2 := Real.log_two_gt_d9
  have b2 := Real.log_two_lt_d9
  have a3 := Real.log_three_gt_d9
  have b3 := Real.log_three_lt_d9
  obtain ⟨a7,b7⟩ := log_seven
  have q4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have q14 : Real.log (14/3) = Real.log 2+Real.log 7-Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (14:ℝ) = 2*7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have q16 : Real.log (16/3) = 4*Real.log 2-Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  have g0 : 0.05663 < gi none ∧ gi none < 0.05664 := by unfold gi; constructor <;> linarith
  have g1 (b : Bool) : 0.08720 < gi (some b) ∧ gi (some b) < 0.08721 := by
    unfold gi; constructor <;> linarith
  rw [Fintype.sum_option,Fintype.sum_bool] at r1
  have l0 := lo' none; have l1 := lo' (some false); have l2 := lo' (some true)
  have h0 := hi' none; have h1 := hi' (some false); have h2 := hi' (some true)
  have y0 : yy (rt none) = 4 := by norm_num [yy,rt]
  have y1 (b : Bool) : yy (rt (some b)) = 5 := by norm_num [yy,rt]
  change gi none*(mm (rt none)*(_-KK none n-_+_)) ≤ _ at l0
  change gi (some false)*(mm (rt (some false))*(_-KK (some false) n-_+_)) ≤ _ at l1
  change gi (some true)*(mm (rt (some true))*(_-KK (some true) n-_+_)) ≤ _ at l2
  change _ ≤ gi none*(mm (rt none)*(_-KK none n-_+_+_)) at h0
  change _ ≤ gi (some false)*(mm (rt (some false))*(_-KK (some false) n-_+_+_)) at h1
  change _ ≤ gi (some true)*(mm (rt (some true))*(_-KK (some true) n-_+_+_)) at h2
  rw [mm_none,q4,y0] at l0 h0
  rw [mm_one,q14,y1] at l1 h1
  rw [mm_two,q16,y1] at l2 h2
  rw [mm_none,mm_one,mm_two] at r1
  rw [log_32] at *
  -- the brackets without the entropy terms
  have B (c : ℝ) {x y z : ℝ} (hx : x < c ∧ c < y) (hz : z ≤ 0) : c*z ≤ x*z ∧ y*z ≤ c*z :=
    ⟨mul_le_mul_of_nonpos_right hx.1.le hz,mul_le_mul_of_nonpos_right hx.2.le hz⟩
  have L1 := (B _ g0 (z := -5*(Real.log 3-Real.log 2)+4*(-(2*Real.log 2)+(Real.log 3-Real.log 2)/2))
    (by linarith)).2
  have L2 := (B _ (g1 false) (z := -4*(Real.log 3-Real.log 2)+14/3*(-(Real.log 2+Real.log 7-Real.log 3)+
    (Real.log 3-Real.log 2)/2)) (by linarith)).2
  have L3 := (B _ (g1 true) (z := -4*(Real.log 3-Real.log 2)+16/3*(-(4*Real.log 2-Real.log 3)+
    (Real.log 3-Real.log 2)/2)) (by linarith)).2
  have H1 := (B _ g0 (z := -5*(Real.log 3-Real.log 2)+4*(-(2*Real.log 2)+Real.log 2+
    2*(Real.log 3-Real.log 2))) (by linarith)).1
  have H2 := (B _ (g1 false) (z := -4*(Real.log 3-Real.log 2)+14/3*(-(Real.log 2+Real.log 7-Real.log 3)+
    Real.log 2+2*(Real.log 3-Real.log 2))) (by linarith)).1
  have H3 := (B _ (g1 true) (z := -4*(Real.log 3-Real.log 2)+16/3*(-(4*Real.log 2-Real.log 3)+
    Real.log 2+2*(Real.log 3-Real.log 2))) (by linarith)).1
  constructor
  · have : -4.68*(Real.log 3-Real.log 2) < (Real.log 3-Real.log 2)*rr n := by
      rw [r1]; linarith only [l0,l1,l2,L1,L2,L3,a2,b2,a3,b3,a7,b7]
    exact lt_of_mul_lt_mul_left (by linarith only [this]) L0.le
  · have : (Real.log 3-Real.log 2)*rr n < -1.14*(Real.log 3-Real.log 2) := by
      rw [r1]; linarith only [h0,h1,h2,H1,H2,H3,a2,b2,a3,b3,a7,b7]
    exact lt_of_mul_lt_mul_left (by linarith only [this]) L0.le

end Kol.Cr
