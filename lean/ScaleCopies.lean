import ScaleMass

/-! # Many later copies at the expansion scale: the claim for most starting cuts -/
namespace Kol.Scale
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.EndsTest Filter Real

variable {h a d n m R x s i j : ℕ} {δ t : ℝ}

/-- The number k = ⌊log₃ N_j⌋ of expansions. -/
def kk (j : ℕ) : ℕ := Nat.log 3 (Kol.u j)

/-- The word length n_j = ⌊X^δ · X/N_{j-k}⌋ with X = N_j. -/
noncomputable def nn (δ : ℝ) (j : ℕ) : ℕ :=
  ⌊(Kol.u j : ℝ)^δ*((Kol.u j : ℝ)/Kol.u (j-kk j))⌋₊

/-- The number of copies ⌊X^δ⌋. -/
noncomputable def mm (δ : ℝ) (j : ℕ) : ℕ := ⌊(Kol.u j : ℝ)^δ⌋₊

lemma u_pos (j : ℕ) : (0:ℝ) < Kol.u j := by
  have := Kol.Pairs.u_ge j
  exact_mod_cast (show 0 < Kol.u j by omega)

lemma lpos (j : ℕ) : 0 ≤ log (Kol.u j) := log_natCast_nonneg _
lemma l3 : 0 < log 3 := log_pos (by norm_num)
lemma l2 : 0 < log 2 := log_pos (by norm_num)

lemma kk_le (j : ℕ) : (kk j : ℝ)*log 3 ≤ log (Kol.u j) := by
  have := Kol.Pairs.u_ge j
  have p : 3^kk j ≤ Kol.u j := Nat.pow_log_le_self 3 (by omega)
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast p)

lemma lt_kk (j : ℕ) : log (Kol.u j) < ((kk j : ℝ)+1)*log 3 := by
  have p : Kol.u j < 3^(kk j+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have := log_lt_log (u_pos j) (show (Kol.u j : ℝ) < 3^(kk j+1) by exact_mod_cast p)
  rw [log_pow] at this
  push_cast at this
  exact this

lemma log_u_le (j : ℕ) : log (Kol.u j) ≤ ((j : ℝ)+1)*log 2 := by
  have p := Kol.Pairs.u_double 0 j
  rw [Nat.zero_add,show Kol.u 0 = 2 from rfl,← pow_succ] at p
  have := log_le_log (u_pos j) (show (Kol.u j : ℝ) ≤ 2^(j+1) by exact_mod_cast p)
  rw [log_pow] at this
  push_cast at this
  exact this

lemma rp (j : ℕ) (s : ℝ) : (Kol.u j : ℝ)^s = exp (log (Kol.u j)*s) := rpow_def_of_pos (u_pos j) s

lemma u_top : Tendsto Kol.u atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_add_right i 2).trans (Kol.Pairs.u_ge i)) tendsto_id

lemma log_u_top : Tendsto (fun j => log (Kol.u j)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp u_top)

lemma kk_top : Tendsto (fun j => (kk j : ℝ)) atTop atTop := by
  have : Tendsto (fun j => log (Kol.u j)/log 3-1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (log_u_top.atTop_div_const l3)
  refine tendsto_atTop_mono (fun j => ?_) this
  have := lt_kk j
  rw [sub_le_iff_le_add,div_le_iff₀ l3]
  exact this.le

lemma u_split (h : i ≤ j) : Kol.u j = P^[i] (Kol.u (j-i)) := by
  change P^[j] 2 = P^[i] (P^[j-i] 2)
  rw [← iterate_add_apply,show i+(j-i) = j by omega]

lemma five_four (hR : 8 ≤ R) (i : ℕ) : (5/4:ℝ)^i*R ≤ P^[i] R := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    have a := Kol.Pairs.P_extra (P^[i] R)
    have b := le_P_iter i R
    have c : 5*P^[i] R ≤ 4*P (P^[i] R) := by omega
    have c : 5*(P^[i] R:ℝ) ≤ 4*(P (P^[i] R):ℝ) := by exact_mod_cast c
    rw [pow_succ]
    nlinarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- The estimate when cut 3 has a separating prefix. -/
theorem claim_sep (A : ¬ Supply 3 3) : ∃ δ > 0, ∀ᶠ j in atTop,
    (((Finset.range (Kol.u j)).filter fun x => ¬ RepIn (nn δ j) (mm δ j) (Kol.u j) x).card : ℝ) ≤
      (Kol.u j : ℝ)^(1-δ) := by
  obtain ⟨h,hh⟩ := sep_iff.mp A
  have h1 : 1 ≤ h := by
    by_contra! w
    rw [show h = 0 by omega] at hh
    exact hh 4 (by decide) rfl
  have hr : (0:ℝ) < h := by exact_mod_cast h1
  have q3 : 3 ≤ 3^h := by calc 3 = 3^1 := rfl
    _ ≤ 3^h := Nat.pow_le_pow_right (by norm_num) h1
  set q : ℕ := 3^h-1 with hq
  have q0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have ql : log q < h*log 3 := by
    rw [← log_pow]
    exact log_lt_log q0 (by exact_mod_cast (show q < 3^h by omega))
  have ll := l3
  have l2' := l2
  set c2 := log 2/log 3 with hc2
  set cq := log q/(h*log 3) with hcq
  have c2l : c2 < 1 := (div_lt_one ll).mpr (log_lt_log (by norm_num) (by norm_num))
  have cql : cq < 1 := (div_lt_one (by positivity)).mpr ql
  have c20 : 0 < c2 := by positivity
  have cq0 : 0 ≤ cq := div_nonneg (log_nonneg q1) (by positivity)
  obtain ⟨t,t1,t2,t3⟩ : ∃ t : ℝ, 1 < t ∧ t*c2 < 1 ∧ t*cq < 1 := by
    have mx : 0 < max c2 cq := lt_max_of_lt_left c20
    obtain ⟨t,a,b⟩ := exists_between ((one_lt_inv₀ mx).mpr (max_lt c2l cql))
    have b := (lt_inv_comm₀ (by linarith) mx).mp b
    have e : t*t⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    refine ⟨t,a,?_,?_⟩
    · have := mul_lt_mul_of_pos_left ((le_max_left c2 cq).trans_lt b) (show 0 < t by linarith)
      linarith
    · have := mul_lt_mul_of_pos_left ((le_max_right c2 cq).trans_lt b) (show 0 < t by linarith)
      linarith
  have lg : 0 < log (5/4) := log_pos (by norm_num)
  set g := log (5/4)/log 3 with hg
  have g0 : 0 < g := by positivity
  let δ := min (min ((1-t*c2)/3) ((1-t*cq)/3)) ((t-1)*g/3)
  have δ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (by have := mul_pos (sub_pos.mpr t1) g0; linarith)
  have d1 : t*c2 ≤ 1-3*δ := by
    have := (min_le_left _ _ : δ ≤ _).trans (min_le_left _ _); linarith
  have d2 : t*cq ≤ 1-3*δ := by
    have := (min_le_left _ _ : δ ≤ _).trans (min_le_right _ _); linarith
  have d3 : 3*δ ≤ (t-1)*g := by
    have := (min_le_right _ _ : δ ≤ _); linarith
  refine ⟨δ,δ0,?_⟩
  set K := exp (((t-1)+h)*log (5/4)) with hK
  have E1 := kk_top.eventually_ge_atTop ((h:ℝ)/(t-1))
  have E2 : ∀ᶠ j : ℕ in atTop, t*c2*((j:ℝ)+1)+6 ≤ j := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((t*c2+6)/(1-t*c2))] with j hj
    rw [div_le_iff₀ (by linarith)] at hj
    linarith
  have E3 := (tendsto_exp_atTop.comp (log_u_top.atTop_mul_const δ0)).eventually_ge_atTop (7+K)
  filter_upwards [E1,E2,E3] with j e1 e2 e3
  simp only [comp_apply] at e3
  set L := log (Kol.u j) with hL
  have L0 : 0 ≤ L := lpos j
  have kl := kk_le j
  have lk := lt_kk j
  rw [← hL] at kl lk
  have kd : (kk j:ℝ) ≤ L/log 3 := (le_div_iff₀ ll).mpr kl
  have dk : L/log 3 ≤ kk j+1 := (div_le_iff₀ ll).mpr lk.le
  let a := ⌊t*kk j/h⌋₊
  have t0 : 0 < t := by linarith
  have a1 : (a:ℝ) ≤ t*kk j/h := Nat.floor_le (by positivity)
  have a2 : t*kk j/h < a+1 := Nat.lt_floor_add_one _
  have ad : ((h*a:ℕ):ℝ) ≤ t*kk j := by
    push_cast
    have := (le_div_iff₀ hr).mp a1
    linarith
  have da : t*kk j-h ≤ ((h*a:ℕ):ℝ) := by
    push_cast
    have := (div_lt_iff₀ hr).mp a2
    linarith
  rw [div_le_iff₀ (by linarith)] at e1
  have kd' : kk j ≤ h*a := by
    have : (kk j:ℝ) ≤ ((h*a:ℕ):ℝ) := by linarith
    exact_mod_cast this
  have dj : h*a+6 ≤ j := by
    have lu := log_u_le j
    rw [← hL] at lu
    have : L/log 3 ≤ c2*((j:ℝ)+1) := by
      rw [hc2,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) ll.le
    have : ((h*a:ℕ):ℝ)+6 ≤ j := by nlinarith
    exact_mod_cast this
  have R8 : 8 ≤ Kol.u (j-h*a) := by have := Kol.Pairs.u_ge (j-h*a); omega
  have eu := u_split (show h*a ≤ j by omega)
  have ck := count hh a (Kol.u (j-h*a)) (nn δ j) (mm δ j)
  rw [← eu,← hq] at ck
  have ck : (((Finset.range (Kol.u j)).filter fun x =>
      ¬ RepIn (nn δ j) (mm δ j) (Kol.u j) x).card : ℝ) ≤
      (P^[h*a] 4:ℝ)+nn δ j*Kol.u (j-h*a)+mm δ j*(3*(q:ℝ)^a) := by exact_mod_cast ck
  have tk : t*kk j ≤ t*(L/log 3) := mul_le_mul_of_nonneg_left kd t0.le
  -- the first four tiles
  have b1 : (P^[h*a] 4:ℝ) ≤ 4*exp (L*(1-2*δ)) := by
    have p : (P^[h*a] 4:ℝ) ≤ 2^(h*a)*4 := by exact_mod_cast PR.P_iter_le (h*a) 4
    have e : (2:ℝ)^(h*a) = exp (((h*a:ℕ):ℝ)*log 2) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    have : ((h*a:ℕ):ℝ)*log 2 ≤ L*(1-2*δ) := by
      have x1 := mul_le_mul_of_nonneg_right (ad.trans tk) l2'.le
      have x2 : t*(L/log 3)*log 2 = L*(t*c2) := by rw [hc2]; ring
      have x3 := mul_le_mul_of_nonneg_left d1 L0
      nlinarith [mul_nonneg L0 δ0.le]
    have := exp_le_exp.mpr this
    rw [e] at p
    linarith
  -- starts too close to the end of a tile
  have b2 : (nn δ j:ℝ)*Kol.u (j-h*a) ≤ K*exp (L*(1-2*δ)) := by
    have fl : (nn δ j:ℝ) ≤ (Kol.u j : ℝ)^δ*((Kol.u j : ℝ)/Kol.u (j-kk j)) :=
      Nat.floor_le (by have := u_pos j; have := u_pos (j-kk j); positivity)
    have sp : Kol.u (j-kk j) = P^[h*a-kk j] (Kol.u (j-h*a)) := by
      rw [u_split (show h*a-kk j ≤ j-kk j by omega)]
      congr 2; omega
    have ff := five_four R8 (h*a-kk j)
    rw [← sp] at ff
    set Rr := (Kol.u (j-h*a):ℝ) with hRr
    set Q := (Kol.u (j-kk j):ℝ) with hQ
    have Q0 : 0 < Q := u_pos _
    have R0 : 0 < Rr := u_pos _
    have rat : Rr/Q ≤ K*exp (-(3*δ*L)) := by
      have p : (5/4:ℝ)^(h*a-kk j) = exp (((h*a:ℕ)-(kk j:ℝ))*log (5/4)) := by
        rw [← Nat.cast_sub kd',exp_nat_mul,exp_log (by norm_num)]
      rw [p] at ff
      have r1 : Rr/Q ≤ exp (-(((h*a:ℕ)-(kk j:ℝ))*log (5/4))) := by
        rw [exp_neg,div_le_iff₀ Q0]
        have e0 := exp_pos (((h*a:ℕ)-(kk j:ℝ))*log (5/4))
        rw [inv_mul_eq_div,le_div_iff₀ e0]
        linarith
      refine r1.trans ?_
      rw [hK,← exp_add]
      apply exp_le_exp.mpr
      have y1 : (t-1)*(L/log 3)-((t-1)+h) ≤ (h*a:ℕ)-(kk j:ℝ) := by nlinarith
      have y2 := mul_le_mul_of_nonneg_right y1 lg.le
      have y3 : (t-1)*(L/log 3)*log (5/4) = (t-1)*g*L := by rw [hg]; ring
      have y4 := mul_le_mul_of_nonneg_right d3 L0
      nlinarith
    calc (nn δ j:ℝ)*Rr ≤ (Kol.u j : ℝ)^δ*((Kol.u j : ℝ)/Q)*Rr :=
          mul_le_mul_of_nonneg_right fl R0.le
      _ = exp (L*δ)*exp L*(Rr/Q) := by
          rw [rp,← hL,hL,exp_log (u_pos j)]; ring
      _ ≤ exp (L*δ)*exp L*(K*exp (-(3*δ*L))) := mul_le_mul_of_nonneg_left rat (by positivity)
      _ = K*exp (L*(1-2*δ)) := by
          rw [show L*(1-2*δ) = L*δ+L+-(3*δ*L) by ring,exp_add,exp_add]; ring
  -- the last sites of each type
  have b3 : (mm δ j:ℝ)*(3*(q:ℝ)^a) ≤ 3*exp (L*(1-2*δ)) := by
    have fl : (mm δ j:ℝ) ≤ exp (L*δ) := by
      rw [hL,← rp]; exact Nat.floor_le (by have := u_pos j; positivity)
    have e : (q:ℝ)^a = exp ((a:ℝ)*log q) := by rw [exp_nat_mul,exp_log q0]
    have z : (a:ℝ)*log q ≤ L*(t*cq) := by
      have z1 : (a:ℝ) ≤ t*(L/log 3)/h := a1.trans (div_le_div_of_nonneg_right tk hr.le)
      have z2 := mul_le_mul_of_nonneg_right z1 (log_nonneg q1)
      have z3 : t*(L/log 3)/h*log q = L*(t*cq) := by rw [hcq]; field_simp
      linarith
    have z' := mul_le_mul_of_nonneg_left d2 L0
    have w : (q:ℝ)^a ≤ exp (L*(1-3*δ)) := by rw [e]; exact exp_le_exp.mpr (z.trans z')
    calc _ ≤ exp (L*δ)*(3*exp (L*(1-3*δ))) := by gcongr
      _ = _ := by rw [show L*(1-2*δ) = L*δ+L*(1-3*δ) by ring,exp_add]; ring
  rw [rp,← hL,show L*(1-δ) = L*δ+L*(1-2*δ) by ring,exp_add]
  have fin := mul_le_mul_of_nonneg_right e3 (exp_pos (L*(1-2*δ))).le
  linarith

/-- The estimate when cut 3 returns at every precision. -/
theorem claim_ret (A : Supply 3 3) (δ0 : 0 < δ) (δ1 : δ ≤ 1/10) : ∀ᶠ j in atTop,
    ∀ x : ℕ, (Kol.u j:ℝ)^(1-δ)-1 ≤ x → ∀ m, Rep (nn δ j) m x := by
  have ll := l3
  have c : log 2/log 3 ≤ 7/10 := by
    rw [div_le_iff₀ ll]
    have : log ((2:ℝ)^10) ≤ log ((3:ℝ)^7) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow,log_pow] at this
    push_cast at this
    linarith
  have E := (tendsto_exp_atTop.comp
    (log_u_top.atTop_mul_const (show (0:ℝ) < 1/10 by norm_num))).eventually_ge_atTop 11
  filter_upwards [E] with j e x hx m
  simp only [comp_apply] at e
  set L := log (Kol.u j) with hL
  have L0 : 0 ≤ L := lpos j
  rw [rp,← hL] at hx
  have big : exp (L*(9/10)) ≤ exp (L*(1-δ)) := exp_le_exp.mpr (by nlinarith)
  have up : exp (L*(1/10)) ≤ exp (L*(9/10)) := exp_le_exp.mpr (by nlinarith)
  have x10 : (10:ℝ) ≤ x := by linarith
  have nb : (nn δ j:ℝ) ≤ exp (L*(8/10)) := by
    have := u_pos j
    have Q := u_pos (j-kk j)
    refine (Nat.floor_le (by positivity)).trans ?_
    have r : (Kol.u j : ℝ)/Kol.u (j-kk j) ≤ 2^kk j := by
      rw [div_le_iff₀ Q]
      by_cases w : kk j ≤ j
      · have := Kol.Pairs.u_double (j-kk j) (kk j)
        rw [Nat.sub_add_cancel w] at this
        exact_mod_cast this
      · have := Kol.Pairs.u_double 0 j
        rw [Nat.zero_add] at this
        rw [show j-kk j = 0 by omega]
        have p : 2^j ≤ 2^kk j := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this.trans (Nat.mul_le_mul_right _ p)
    have s : (2:ℝ)^kk j ≤ exp (L*(7/10)) := by
      rw [show (2:ℝ)^kk j = exp ((kk j:ℝ)*log 2) by rw [exp_nat_mul,exp_log (by norm_num)]]
      apply exp_le_exp.mpr
      have k1 : (kk j:ℝ) ≤ L/log 3 := (le_div_iff₀ ll).mpr (kk_le j)
      have k2 := mul_le_mul_of_nonneg_right k1 l2.le
      have k3 : L/log 3*log 2 = L*(log 2/log 3) := by ring
      have k4 := mul_le_mul_of_nonneg_left c L0
      linarith
    rw [rp,← hL]
    calc _ ≤ exp (L*δ)*exp (L*(7/10)) := mul_le_mul_of_nonneg_left (r.trans s) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)
  have split : exp (L*(9/10)) = exp (L*(1/10))*exp (L*(8/10)) := by rw [← exp_add]; ring_nf
  have pos := exp_pos (L*(8/10))
  have one : 1 ≤ exp (L*(8/10)) := one_le_exp (by positivity)
  have : 5*(nn δ j:ℝ) ≤ x := by nlinarith
  have : 5*nn δ j ≤ x := by exact_mod_cast this
  exact many (strong_fifth A (by exact_mod_cast x10) (by omega)) m

open Classical in
/-- **Claim.** At all but at most X^(1-δ) of the cuts x < X = N_j the word of length n_j has at
least ⌊X^δ⌋ pairwise disjoint strictly later copies, disjoint from the original. If cut 3 has a
separating prefix, the original and all the copies end by X. -/
theorem claim : ∃ δ > 0, ∀ᶠ j in atTop,
    (((Finset.range (Kol.u j)).filter fun x => ¬ Rep (nn δ j) (mm δ j) x).card : ℝ) ≤
      (Kol.u j : ℝ)^(1-δ) ∧
    ((∃ h, ∀ c > 3, phs h c ≠ phs h 3) →
      (((Finset.range (Kol.u j)).filter fun x => ¬ RepIn (nn δ j) (mm δ j) (Kol.u j) x).card : ℝ) ≤
        (Kol.u j : ℝ)^(1-δ)) := by
  by_cases A : Supply 3 3
  · refine ⟨1/10,by norm_num,?_⟩
    filter_upwards [claim_ret A (show (0:ℝ) < 1/10 by norm_num) le_rfl] with j hj
    refine ⟨?_,fun s => absurd A (sep_iff.mpr s)⟩
    have sub : ((Finset.range (Kol.u j)).filter fun x => ¬ Rep (nn (1/10) j) (mm (1/10) j) x) ⊆
        Finset.range ⌈(Kol.u j:ℝ)^(1-(1/10:ℝ))-1⌉₊ := by
      intro x hx
      have bad := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_range,Nat.lt_ceil]
      by_contra! w
      exact bad (hj x w _)
    have one : 1 ≤ (Kol.u j:ℝ)^(1-(1/10:ℝ)) := by
      rw [rp]; exact one_le_exp (mul_nonneg (lpos j) (by norm_num))
    have c := Finset.card_le_card sub
    rw [Finset.card_range] at c
    have := Nat.ceil_lt_add_one (sub_nonneg.mpr one)
    have c : (((Finset.range (Kol.u j)).filter fun x =>
        ¬ Rep (nn (1/10) j) (mm (1/10) j) x).card:ℝ) ≤ ⌈(Kol.u j:ℝ)^(1-(1/10:ℝ))-1⌉₊ := by
      exact_mod_cast c
    linarith
  · obtain ⟨δ,δ0,H⟩ := claim_sep A
    refine ⟨δ,δ0,?_⟩
    filter_upwards [H] with j hj
    have sub : ((Finset.range (Kol.u j)).filter fun x => ¬ Rep (nn δ j) (mm δ j) x) ⊆
        (Finset.range (Kol.u j)).filter fun x => ¬ RepIn (nn δ j) (mm δ j) (Kol.u j) x := by
      intro x hx
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨a,fun g => b g.rep⟩
    refine ⟨le_trans ?_ hj,fun _ => hj⟩
    exact_mod_cast Finset.card_le_card sub

#print axioms claim
#print axioms claim_ret
end Kol.Scale
