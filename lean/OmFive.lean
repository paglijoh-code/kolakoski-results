import OmSeven

/-! structure/one-mean, Theorem 5: the tails under e_m = O(1/m) and under e_m = o(1/m). -/
namespace Kol.Om
open List hiding range
open Kol.Lc Kol.Lc.Schr Kol.Lc.Cut Kol.Rm Filter Topology
open Kol.FS (Ex)
variable {k n i j a m H : ℕ} {x y z : Ray} {c : Bool} {ε B δ t s : ℝ}

local notation "η" => Lc.Cut.eta

lemma Pr_nonneg (k H : ℕ) (y : Ray) (t : ℝ) : 0 ≤ Pr k H y t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma Pr_le_one (h : k ≤ H) (y : Ray) (t : ℝ) : Pr k H y t ≤ 1 := by
  rw [Pr,div_le_one (ex_pos H y)]
  have := countP_le_length (p := fun p : List Bool × Bool => decide (t ≤ |be p.1-psi H y|)) (l := mt k (H-k) [true] y)
  rw [mt_length,Nat.add_sub_cancel' h] at this
  exact_mod_cast this

lemma rr_le (h : 1 ≤ k) (e1 : ε ≤ 1/8) : rr ε k ≤ 54*(0.892:ℝ)^k := by
  have a := N_low k h
  have b := four_pow e1 k
  have f2 : (1.1893:ℝ)^k ≤ 0.892^k*(4/3)^k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have c : (4/3:ℝ)^k = (4/3)^(k-1)*(4/3) := by rw [← pow_succ]; congr 1; omega
  have := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 0.892^k by positivity)
  rw [c] at f2
  have p : (0:ℝ) < 0.892^k := by positivity
  have := N_pos' k
  rw [rr,div_le_iff₀ (N_pos' _)]; nlinarith

lemma rr_small (h : 80 ≤ k) (e1 : ε ≤ 1/8) : rr ε k ≤ (0.95:ℝ)^k := by
  refine (rr_le (by omega) e1).trans ?_
  have e : (0.892:ℝ)^k = (0.892/0.95)^k*0.95^k := by rw [← mul_pow]; norm_num
  have q : (0.892/0.95:ℝ)^k ≤ 1/54 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans (by norm_num)
  have p : (0:ℝ) < 0.95^k := by positivity
  rw [e]; nlinarith

lemma k_pow (k : ℕ) : (k:ℝ)*0.95^k ≤ 20 := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/19 by norm_num) k
  have e : (1+1/19:ℝ)^k*0.95^k = 1 := by rw [← mul_pow]; norm_num
  have p : (0:ℝ) < 0.95^k := by positivity
  nlinarith

/-- **Theorem 5(a)**. -/
theorem five_a {A : ℝ} (h : ∀ᶠ m : ℕ in atTop, m*ee m ≤ A) :
    ∃ k0, ∀ k ≥ k0, ∀ H ≥ k, ∀ y : Ray, ∀ t : ℝ, 0 < t → t ≤ 2 →
      Pr k H y t ≤ 3*Real.exp (-(5e-7*t^2*k/(1+A^2))) := by
  obtain ⟨m0,h⟩ := eventually_atTop.1 h
  refine ⟨80+8*(m0+2),fun k hk H hH y t t0 t2 => ?_⟩
  set A1 := max A 1 with hA1
  have a1 : 1 ≤ A1 := le_max_right _ _
  have a2 : A ≤ A1 := le_max_left _ _
  have a3 : A1^2 ≤ 1+A^2 := by
    rcases max_cases A 1 with ⟨e,_⟩ | ⟨e,_⟩
    · rw [hA1,e]; linarith
    · rw [hA1,e]; nlinarith
  have kr : (80:ℝ)+8*(m0+2) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by have : (0:ℝ) ≤ m0 := Nat.cast_nonneg _; linarith
  have hB : ∀ h : ℕ, 1/8*(k:ℝ) ≤ h → h*η h ≤ 1/8*(16*A1) := by
    intro l hl
    have l1 : m0+2 ≤ l := by
      have : (m0:ℝ)+2 ≤ l := by linarith
      exact_mod_cast this
    obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by omega⟩
    rw [eta_ee]
    have := h m (by omega)
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have := mul_le_mul_of_nonneg_right m1 (ee_nonneg m)
    push_cast; linarith
  set q := 5e-7*t^2*k/(1+A^2) with hq
  have pA : 0 < 1+A^2 := by positivity
  by_cases ht : 4*rr (1/8) k ≤ t
  · refine (seven_i (by norm_num) le_rfl (by omega) (by linarith) hB hH y ht).trans ?_
    have g : Gt (16*A1) k t ≤ 2*Real.exp (-q) := by
      unfold Gt
      gcongr
      rw [hq,show 5e-7*t^2*k/(1+A^2) = k*(5e-7*t^2/(1+A^2)) by ring]
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) k0.le
      · rw [div_le_div_iff₀ pA (by positivity)]
        have := mul_le_mul_of_nonneg_left a3 (sq_nonneg t)
        nlinarith [sq_nonneg (t*A1)]
      · rw [div_le_div_iff₀ pA (by positivity)]
        have w : A1 ≤ 1+A^2 := by nlinarith
        have := mul_le_mul_of_nonneg_left w t0.le
        have : t^2*A1 ≤ 2*(t*A1) := by
          have : 0 < t*A1 := by positivity
          nlinarith
        have : 0 < t*A1 := by positivity
        nlinarith
    have r : rr (1/8) k ≤ Real.exp (-q) := by
      refine (rr_small (by omega) le_rfl).trans ?_
      have q1 : q ≤ k*(2e-6) := by
        rw [hq,div_le_iff₀ pA]
        have : t^2 ≤ 4 := by nlinarith
        have := mul_le_mul_of_nonneg_right this k0.le
        nlinarith [mul_nonneg k0.le (sq_nonneg A)]
      have e : Real.exp (-(k*(2e-6))) = Real.exp (-2e-6)^k := by rw [← Real.exp_nat_mul]; congr 1; ring
      have : (0.95:ℝ) ≤ Real.exp (-2e-6) := by linarith [Real.add_one_le_exp (-2e-6:ℝ)]
      exact (pow_le_pow_left₀ (by norm_num) this k).trans (e.symm.le.trans (Real.exp_le_exp.2 (by linarith)))
    linarith
  · rw [not_le] at ht
    refine (Pr_le_one hH y t).trans ?_
    have a := rr_small (k := k) (ε := 1/8) (by omega) le_rfl
    have b := k_pow k
    have c : t*k ≤ 80 := by
      have := mul_le_mul_of_nonneg_right (ht.le.trans (mul_le_mul_of_nonneg_left a (by norm_num))) k0.le
      linarith
    have q1 : q ≤ 0.01 := by
      rw [hq,div_le_iff₀ pA]
      have : t^2*k ≤ 160 := by nlinarith
      nlinarith [sq_nonneg A]
    linarith [Real.add_one_le_exp (-q)]

/-! ### e_m = o(1/m) -/

/-- The hypothesis e_m = o(1/m). -/
def Lit : Prop := Tendsto (fun m : ℕ => m*ee m) atTop (𝓝 0)

lemma Lit.small (h : Lit) (e0 : 0 < ε) (t0 : 0 < t) (C : ℝ) : ∃ B, 0 < B ∧
    (∀ᶠ k : ℕ in atTop, ∀ h : ℕ, ε*k ≤ h → h*η h ≤ ε*B) ∧ ∀ k : ℕ, Gt B k t ≤ 2*Real.exp (-(C*k)) := by
  set D := max C 1
  have d1 : 1 ≤ D := le_max_right _ _
  have dC : C ≤ D := le_max_left _ _
  refine ⟨t/(82*D),by positivity,?_,fun k => ?_⟩
  · have p : 0 < ε*(t/(82*D))/2 := by positivity
    obtain ⟨m0,h⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds p))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (((m0:ℝ)+2)/ε)] with k hk l hl
    rw [div_le_iff₀ e0] at hk
    have l1 : m0+2 ≤ l := by
      have : (m0:ℝ)+2 ≤ l := by linarith
      exact_mod_cast this
    obtain ⟨m,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by omega⟩
    rw [eta_ee]
    have := h m (by omega)
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have := mul_le_mul_of_nonneg_right m1 (ee_nonneg m)
    push_cast; linarith
  · unfold Gt
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
    rw [mul_comm C]
    refine mul_le_mul_of_nonneg_left (dC.trans (le_min ?_ ?_)) (Nat.cast_nonneg k)
    · rw [show t^2/(6624*(t/(82*D))^2) = 6724/6624*D^2 by field_simp; ring]
      nlinarith
    · rw [show t/(8*(t/(82*D))) = 82/8*D by field_simp]
      linarith

/-- The supremum in Theorem 5(b), over all heights H = k+p.1 and all columns p.2. -/
noncomputable def Su (k : ℕ) (t : ℝ) : ℝ := ⨆ p : ℕ × Ray, Pr k (k+p.1) p.2 t

lemma Su_bdd (k : ℕ) (t : ℝ) : BddAbove (Set.range fun p : ℕ × Ray => Pr k (k+p.1) p.2 t) :=
  ⟨1,by rintro _ ⟨p,rfl⟩; exact Pr_le_one (Nat.le_add_right _ _) _ _⟩

lemma ones_g (n : ℕ) : (cf n fun _ => false) = fun _ => false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cf_succ,ih]; funext i; cases i <;> rfl

/-- The tile with the column 11…1. -/
lemma cap (h : 1 ≤ k) : Ex k [false] (fun _ => false) = [false] ∧
    ((ex (k+1) fun _ => false).length:ℝ) = Tr.N (k-1) := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  have z0 : (fun _ => false : Ray) = cf (i+1) fun _ => false := (ones_g _).symm
  have w1 : Ex (i+1) [false] (fun _ => false) = [false] := by
    rw [z0]; have := wait_ex (i+1) 0 fun _ => false; rw [Nat.zero_add] at this; exact this
  refine ⟨w1,?_⟩
  have w2 : ((Ex (i+1) [false] (Lc.g false fun _ => false)).length:ℝ)+1 = Tr.N i := by
    rw [z0,g_cf,ct_succ]; exact ones_len i _
  have e : (fun _ => false : Ray) = co false fun _ => false := by funext i; cases i <;> rfl
  conv_lhs => rw [e]
  rw [ex_f,length_append,w1,length_singleton,Nat.add_sub_cancel,← w2]; push_cast; ring

lemma psi_low (n : ℕ) (y : Ray) : -1/3-4/3/(ex n y).length ≤ psi n y := by
  have h := third _ (CX.smooth_nt _ (smooth_Ex (smooth_one true) n y))
  have c := DZ.count_add (Ex n [true] y)
  have p := ex_pos n y
  have m := be_mul (ex n y)
  change psi n y*_ = _ at m
  have d : ((d (ex n y):ℤ):ℝ) = 2*((ex n y).count true:ℝ)-(ex n y).length := by
    have c : ((ex n y).count true:ℝ)+(ex n y).count false = (ex n y).length := by exact_mod_cast c
    unfold Kol.d; push_cast; linarith
  have h : ((ex n y).length:ℝ) ≤ 3*(ex n y).count true+2 := by exact_mod_cast h
  rw [d] at m
  have : -1/3-4/3/((ex n y).length:ℝ) = (-(ex n y).length/3-4/3)/(ex n y).length := by field_simp
  rw [this,div_le_iff₀ p]; linarith

lemma cap_low (h1 : 1 ≤ k) (h : t ≤ 2/3-4/3/Tr.N (k-1)) : 1/(Tr.N k:ℝ) ≤ Su k t := by
  obtain ⟨w1,w2⟩ := cap h1
  refine le_trans ?_ (le_ciSup (Su_bdd k t) (1,fun _ => false))
  have n := N_mono (show k-1 ≤ k by omega)
  have n : (Tr.N (k-1):ℝ) ≤ Tr.N k := by exact_mod_cast n
  have l := psi_low (k+1) fun _ => false
  rw [w2] at l
  have e : (fun _ => false : Ray) = co false fun _ => false := by funext i; cases i <;> rfl
  have mem : (([false],false) : List Bool × Bool) ∈ mt k (k+1-k) [true] (fun _ => false) := by
    rw [Nat.add_sub_cancel_left,e,mt_co,show E false [true] = [false]++[false] from rfl,mt_append,mt_zero,w1]
    simp
  have pos : 0 < (mt k (k+1-k) [true] fun _ => false).countP
      (fun p => decide (t ≤ |be p.1-psi (k+1) fun _ => false|)) := by
    refine countP_pos_iff.2 ⟨_,mem,decide_eq_true ?_⟩
    have : be [false] = -1 := by simp [be,Kol.d]
    rw [this,abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  change _ ≤ Pr k (k+1) _ t
  rw [Pr,w2]
  exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast pos) (N_pos' _) n

lemma N_up (k : ℕ) : (Tr.N k:ℝ) ≤ 2^(k+1) := by
  have := N_two k 0
  rw [Nat.add_zero] at this
  have e : Tr.N 0 = 2 := rfl
  rw [e] at this; rw [pow_succ]; exact_mod_cast this

lemma rr_lim (e1 : ε ≤ 1/8) : Tendsto (rr ε) atTop (𝓝 0) := by
  have : Tendsto (fun k : ℕ => 54*(0.892:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.892) (by norm_num)).const_mul 54
  refine squeeze_zero' (.of_forall fun k => (rr_pos ε k).le) ?_ this
  filter_upwards [eventually_ge_atTop 1] with k hk using rr_le hk e1

lemma Su_up (h : Lit) (t0 : 0 < t) (e0 : 0 < ε) (e1 : ε ≤ 1/8) :
    ∀ᶠ k : ℕ in atTop, Su k t ≤ 44*(4:ℝ)^(ε*k)/Tr.N k := by
  obtain ⟨B,B0,hB,hG⟩ := h.small e0 t0 1
  filter_upwards [hB,eventually_ge_atTop 8,(rr_lim e1).eventually (ge_mem_nhds (show 0 < t/4 by linarith))] with k hB k8 hr
  refine ciSup_le fun p => ?_
  refine (seven_i e0 e1 k8 B0 hB (Nat.le_add_right _ _) p.2 (by linarith)).trans ?_
  have g := hG k
  have p1 : (1:ℝ) ≤ (4:ℝ)^(ε*k) := Real.one_le_rpow (by norm_num) (by positivity)
  have n := N_up k
  have e : Real.exp (-(1*k)) ≤ 2/Tr.N k := by
    rw [le_div_iff₀ (N_pos' _),one_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have : (2:ℝ)^k ≤ Real.exp k := by
      have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) k
      rwa [← Real.exp_nat_mul,mul_one] at this
    rw [pow_succ] at n; linarith
  have : 4/(Tr.N k:ℝ) ≤ 4*(4:ℝ)^(ε*k)/Tr.N k := by
    have := N_pos' k
    gcongr; linarith
  have e2 : 44*(4:ℝ)^(ε*k)/Tr.N k = rr ε k+4*(4:ℝ)^(ε*k)/Tr.N k := by unfold rr; ring
  have e3 : 2*(2/(Tr.N k:ℝ)) = 4/Tr.N k := by ring
  rw [e2]; linarith

/-- **Theorem 5(b)**: the supremum is N_k^{−1+o(1)}. -/
theorem five_b (h : Lit) (t0 : 0 < t) (t1 : t < 2/3) :
    Tendsto (fun k => Real.log (Su k t)/Real.log (Tr.N k)) atTop (𝓝 (-1)) := by
  set l := Real.log (4/3) with hl
  have l0 : 0 < l := Real.log_pos (by norm_num)
  have l4 : Real.log 4 ≤ 5*l := by
    have : Real.log ((4/3:ℝ)^5) = 5*l := by rw [Real.log_pow,hl]; norm_num
    rw [← this]; exact Real.log_le_log (by norm_num) (by norm_num)
  have nl : ∀ k : ℕ, 1 ≤ k → ((k:ℝ)-1)*l ≤ Real.log (Tr.N k) := by
    intro k hk
    have := Real.log_le_log (by positivity) (N_low k hk)
    rwa [Real.log_pow,Nat.cast_sub hk,Nat.cast_one] at this
  have low : ∀ᶠ k : ℕ in atTop, 1/(Tr.N k:ℝ) ≤ Su k t := by
    have : Tendsto (fun k : ℕ => (4/3:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have := (tendsto_sub_atTop_nat 2).eventually (this.eventually_ge_atTop ((4/3)/(2/3-t)))
    filter_upwards [this,eventually_ge_atTop 2] with k hk k2
    refine cap_low (by omega) ?_
    have a := N_low (k-1) (by omega)
    rw [show k-1-1 = k-2 by omega] at a
    have p : 0 < 2/3-t := by linarith
    have := hk.trans a
    rw [div_le_iff₀ p] at this
    have : 4/3/(Tr.N (k-1):ℝ) ≤ 2/3-t := by rw [div_le_iff₀ (N_pos' _)]; linarith
    linarith
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [low,eventually_ge_atTop 2] with k hk k2
    have n0 : 0 < Real.log (Tr.N k) := by
      have k2 : (2:ℝ) ≤ k := by exact_mod_cast k2
      have := nl k (by omega)
      nlinarith
    have := Real.log_le_log (by have := N_pos' k; positivity) hk
    rw [one_div,Real.log_inv] at this
    refine hb.trans_le ?_
    rw [le_div_iff₀ n0]; linarith
  · set θ := min (b+1) 1 with hθ
    have q0 : 0 < θ := lt_min (by linarith) one_pos
    have q1 : θ ≤ 1 := min_le_right _ _
    have q2 : θ ≤ b+1 := min_le_left _ _
    have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((Real.log 44+θ*l)*8/(3*θ*l))
    filter_upwards [low,Su_up h t0 (show 0 < θ/8 by linarith) (by linarith),eventually_ge_atTop 2,ev] with k hk hu k2 ke
    have n1 := nl k (by omega)
    have k2' : (2:ℝ) ≤ k := by exact_mod_cast k2
    have n0 : 0 < Real.log (Tr.N k) := by nlinarith
    have np := N_pos' k
    have s0 : 0 < Su k t := lt_of_lt_of_le (by positivity) hk
    have := Real.log_le_log s0 hu
    rw [Real.log_div (by positivity) np.ne',Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by norm_num)] at this
    rw [div_lt_iff₀ n0]
    rw [div_lt_iff₀ (by positivity)] at ke
    have a1 := mul_le_mul_of_nonneg_left l4 (show 0 ≤ θ/8*k by positivity)
    have a2 := mul_le_mul_of_nonneg_left n1 q0.le
    have a3 := mul_le_mul_of_nonneg_right q2 n0.le
    nlinarith

/-- **Theorem 5(c)**. -/
theorem five_c (h : Lit) (t0 : 0 < t) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ H ≥ k, ∀ y : Ray, Pr2 k H y t ≤ Real.exp (-(C*k)) := by
  set D := max C 0+1 with hD
  have d1 : 1 ≤ D := by linarith [le_max_right C 0]
  have dC : C+1 ≤ D := by linarith [le_max_left C 0]
  have e0 : 0 < 1/(10*D) := by positivity
  have e1 : 1/(10*D) ≤ 1/8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨B,B0,hB,hG⟩ := h.small e0 t0 D
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 52
  filter_upwards [hB,eventually_ge_atTop 8,(rr_lim e1).eventually (ge_mem_nhds (show 0 < t/4 by linarith)),ev] with k hB k8 hr k52 H hH y
  refine (seven_ii e0 e1 k8 B0 hB hH y (by linarith)).trans ?_
  have g := hG k
  have p : (0.892:ℝ)^((k:ℝ)/(1/(10*D))) ≤ Real.exp (-(D*k)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.892 by norm_num)
    have e : (k:ℝ)/(1/(10*D)) = 10*(D*k) := by field_simp
    have : 0 ≤ D*k := by positivity
    rw [e]; nlinarith
  have e : Real.exp (-(D*k)) ≤ Real.exp (-(C*k))*Real.exp (-k) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right dC (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have f : 52*Real.exp (-(k:ℝ)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]; linarith [Real.add_one_le_exp (k:ℝ)]
  have := mul_le_mul_of_nonneg_left f (Real.exp_pos (-(C*k))).le
  linarith

end Kol.Om
