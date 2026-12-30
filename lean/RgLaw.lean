import RgRate
import RgSeq

/-!
# structure/decoding-group-random-elements, §5: Theorem D, the uniform law

The parameter is q = e^{−ε} with 0 < ε ≤ 1/16; at the end ε = λ/n.
-/

namespace Kol.Rg
open Finset
open Kol.Fx

variable {n : ℕ}

section par
variable {q ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1/16) (hq : q = Real.exp (-ε))
include hq
lemma q0 : 0 ≤ q := by rw [hq]; exact (Real.exp_pos _).le
include e0
lemma q1 : q ≤ 1 := by rw [hq,Real.exp_le_one_iff]; linarith

omit e0 in
/-- *Step 1*: h_j ≤ ε. -/
lemma hh_le (n : ℕ) : hh (n+1) q ≤ ε := by
  calc _ ≤ Ex (n+1) fun g => ε*(fx (n+1) g:ℝ) := Ex_mono fun g _ => by
        unfold wf qf
        rw [hq,← Real.exp_nat_mul]
        have := Real.add_one_le_exp ((fx (n+1) g:ℝ)*(-ε))
        linarith
    _ = _ := by rw [Ex_mul,mean_F,mul_one]
/-- x₂ = ε/h₂ is between 1 and 1 + 4ε. -/
lemma x_two : 1 ≤ ε/hh 2 q ∧ ε/hh 2 q ≤ 1+4*ε ∧ 0 < hh 2 q := by
  have p : 0 < 1-Real.exp (-(4*ε)) := by
    have : Real.exp (-(4*ε)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h : hh 2 q = (1-Real.exp (-(4*ε)))/4 := by
    rw [hh_two,hq,← Real.exp_nat_mul]; congr 3; push_cast; ring
  have h' : 0 < hh 2 q := by rw [h]; positivity
  refine ⟨(one_le_div h').2 (hh_le hq 1),?_,h'⟩
  rw [div_le_iff₀ h',h]
  have a := Real.add_one_le_exp (4*ε)
  have b := mul_le_mul_of_nonneg_right a (Real.exp_pos (-(4*ε))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at b
  linarith
include e1
lemma hh_pos (n : ℕ) : 0 < hh (n+2) q := by
  induction n with
  | zero => exact (x_two e0 hq).2.2
  | succ n ih =>
    have b := (four_a (q0 hq) (q1 e0 hq) n).2
    have := mul_le_mul_of_nonneg_right (hh_le hq n) ih.le
    show 0 < hh (n+3) q
    nlinarith
lemma hh_incr (n : ℕ) : 2 ≤ 1/hh (n+3) q-1/hh (n+2) q ∧ 1/hh (n+3) q-1/hh (n+2) q ≤ 2+16*ε :=
  incr_of (h := fun i => hh (i+2) q) e0 e1 (hh_pos e0 e1 hq) (fun i => hh_le hq (i+1))
    (fun i => (four_a (q0 hq) (q1 e0 hq) i).1) (four_a_two (q := q))
    (fun i => (four_a (q0 hq) (q1 e0 hq) (i+1)).2) n
/-- **Formula (4)**: ε/h_j = 1 + 2jε + O(ε). -/
theorem x_near {L : ℝ} (n : ℕ) (hn : ε*n ≤ L) :
    |ε/hh (n+2) q-(1+2*ε*((n:ℝ)+2))| ≤ (4+16*L)*ε := by
  have a := x_of (h := fun i => hh (i+2) q) e0 (hh_incr e0 e1 hq) n
  change 2*ε*n ≤ ε/hh (n+2) q-ε/hh 2 q ∧ ε/hh (n+2) q-ε/hh 2 q ≤ 2*ε*n+16*ε*(ε*n) at a
  have b := x_two e0 hq
  have c := mul_le_mul_of_nonneg_left hn e0.le
  have d : 0 ≤ ε*(ε*n) := by positivity
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2.1]
lemma x_ge (n : ℕ) : 1 ≤ ε/hh (n+2) q := (one_le_div (hh_pos e0 e1 hq n)).2 (hh_le hq (n+1))
lemma x_mono (n k : ℕ) : ε/hh (n+2) q ≤ ε/hh (n+k+2) q := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have a := mul_le_mul_of_nonneg_left (hh_incr e0 e1 hq (n+k)).1 e0.le
    refine ih.trans ?_
    show ε/hh (n+k+2) q ≤ ε/hh (n+k+3) q
    have : ε*(1/hh (n+k+3) q-1/hh (n+k+2) q) = ε/hh (n+k+3) q-ε/hh (n+k+2) q := by ring
    linarith

omit e1 in
/-- One lift loses at most the share 4ε. -/
lemma lift_loss {R : Pn (n+2) → ℝ} (hV : Van (n+2) R) (hR : ∀ g ∈ Ga (n+2), 0 ≤ R g) :
    0 ≤ Ex (n+2) R-Ex (n+3) (lift (n+2) q R) ∧
      Ex (n+2) R-Ex (n+3) (lift (n+2) q R) ≤ 4*ε*Ex (n+2) R := by
  have e := lift_mean q hV
  have h0 := q0 hq
  have h1 := q1 e0 hq
  have a : 0 ≤ Ex (n+2) fun g => hat (n+2) R g*Ph (n+2) q g := Ex_nonneg fun g hg =>
    mul_nonneg (hat_nonneg hg hR) (Ph_nonneg h0 h1 hg)
  have b : Ex (n+2) (fun g => hat (n+2) R g*Ph (n+2) q g) ≤ 4*ε*Ex (n+2) R := by
    rw [← Ex_hat_one R,← Ex_mul]
    refine Ex_mono fun g hg => ?_
    have p : Ph (n+2) q g ≤ 4*ε := by
      refine (Ph_le h0 h1 hg).trans ?_
      have c := hh_le hq n
      have c0 := hh_nonneg h0 h1 (n+1)
      rcases Ei_01 g with e | e
      · rw [e]; linarith
      · rw [e]; linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right p (hat_nonneg hg hR)
  change Ex (n+3) (lift (n+2) q R) = _ at e
  rw [e]
  constructor <;> linarith

/-- **Formula (5)** for a family R_j of functions, each the lift of the one before from level m + 2 on. -/
theorem chain {R : ∀ j, Pn j → ℝ} {L : ℝ} (hL : 0 ≤ L) (m : ℕ) (hV : ∀ i, Van (m+i+2) (R (m+i+2)))
    (hR : ∀ i, ∀ g ∈ Ga (m+i+2), 0 ≤ R (m+i+2) g)
    (l : ∀ i, ∀ w ∈ Ga (m+i+3), R (m+i+3) w = lift (m+i+2) q (R (m+i+2)) w) (i : ℕ) (hi : ε*i ≤ L) :
    |Ex (m+i+2) (R (m+i+2))*(ε/hh (m+i+2) q)^2-Ex (m+2) (R (m+2))*(ε/hh (m+2) q)^2| ≤
      (7+200*L)*Real.exp (7+200*L)*ε*(Ex (m+2) (R (m+2))*(ε/hh (m+2) q)^2) := by
  have h0 := q0 hq
  have h1 := q1 e0 hq
  let ρ : ℕ → ℝ := fun j => Ex (j+2) (R (j+2))
  have E : ∀ i, ρ (m+i+1) = Ex (m+i+3) (lift (m+i+2) q (R (m+i+2))) := fun i => Ex_congr (l i)
  have s1 : ∀ i, 0 ≤ ρ (m+i)-ρ (m+i+1) ∧ ρ (m+i)-ρ (m+i+1) ≤ 4*ε*ρ (m+i) := fun i => by
    rw [E i]; exact lift_loss e0 hq (hV i) (hR i)
  have s2 : ∀ i, 4*hh (m+i+2) q*ρ (m+i+1)-4*ρ (m+i)*(hh (m+i+2) q-hh (m+i+3) q) ≤
      ρ (m+i+1)-ρ (m+i+2) ∧ ρ (m+i+1)-ρ (m+i+2) ≤ 4*hh (m+i+2) q*ρ (m+i+1) := fun i => by
    have b := four_b h0 h1 (hV i) (hR i)
    have e3 : ρ (m+i+2) = Ex (m+i+4) (lift (m+i+3) q (lift (m+i+2) q (R (m+i+2)))) := by
      have e : ρ (m+i+2) = Ex (m+i+4) (lift (m+i+3) q (R (m+i+3))) := Ex_congr (l (i+1))
      rw [e]
      refine Ex_congr fun w _ => ?_
      unfold lift
      exact congrArg₂ (· + ·) (jo_congr (l i) (fun _ _ => rfl) w) (jo_congr (fun _ _ => rfl) (l i) w)
    rw [e3,E i]
    exact b
  have s0 : ∀ i, 0 ≤ ρ (m+i) := fun i => Ex_nonneg (hR i)
  have s3 : ∀ i, 0 ≤ hh (m+i+2) q-hh (m+i+3) q ∧ hh (m+i+2) q-hh (m+i+3) q ≤ 2*ε^2 := fun i => by
    have a := four_a h0 h1 (m+i)
    have p := hh_pos e0 e1 hq (m+i)
    have d := mul_le_mul (hh_le hq (m+i)) (hh_le hq (m+i+1)) p.le e0.le
    constructor
    · linarith [a.1,sq_nonneg (hh (m+i+2) q)]
    · linarith [a.2]
  have p := fun i => hh_pos e0 e1 hq (m+i)
  have le := fun i => hh_le hq (m+i+1)
  have inc := fun i => hh_incr e0 e1 hq (m+i)
  change |ρ (m+i)*(ε/hh (m+i+2) q)^2-ρ (m+0)*(ε/hh (m+0+2) q)^2| ≤
    _*(ρ (m+0)*(ε/hh (m+0+2) q)^2)
  obtain ⟨η,hη⟩ : ∃ η : ℕ → ℝ, ∀ j, η j = hh (j+2) q := ⟨_,fun _ => rfl⟩
  have e' : ∀ j, hh (j+3) q = η (j+1) := fun j => (hη (j+1)).symm
  simp only [e',← hη] at p le inc s2 s3 ⊢
  clear_value ρ
  exact chain_of (h := fun i => η (m+i)) (r := fun i => ρ (m+i)) e0 e1 hL p le inc s3 s0 s1 s2 i hi

/-- The constant of (5). -/
noncomputable def kap (L : ℝ) : ℝ := (7+200*L)*Real.exp (7+200*L)
omit e0 e1 hq in
lemma kap_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ kap L := by unfold kap; positivity

/-- *Step 3*: μ_m = 1/x_m² + O(ε). -/
lemma mu_near {L : ℝ} (hL : 0 ≤ L) (n : ℕ) (hn : ε*n ≤ L) :
    |mu (n+2) q-1/(ε/hh (n+2) q)^2| ≤ (2*kap L+12)*ε := by
  have h0 := q0 hq
  have c := chain e0 e1 hq (R := fun j => Mf j q) hL 0 (fun i => Mf_V q)
    (fun i g _ => Mf_nonneg h0 g) (fun i w hw => Mf_lift q hw) n hn
  have e : 0+n+2 = n+2 := by omega
  rw [e] at c
  change |mu (n+2) q*(ε/hh (n+2) q)^2-mu 2 q*(ε/hh 2 q)^2| ≤ kap L*ε*(mu 2 q*(ε/hh 2 q)^2) at c
  have m2 : mu 2 q = Real.exp (-(4*ε)) := by
    rw [(four_c_two q).1,hq,← Real.exp_nat_mul]; congr 1; push_cast; ring
  have x2 := x_two e0 hq
  have m0 : 0 < mu 2 q := by rw [m2]; exact Real.exp_pos _
  have m1 : mu 2 q ≤ 1 := by rw [m2,Real.exp_le_one_iff]; linarith
  have m3 : 1-4*ε ≤ mu 2 q := by rw [m2]; linarith [Real.add_one_le_exp (-(4*ε))]
  have y1 : 1 ≤ (ε/hh 2 q)^2 := one_le_pow₀ x2.1
  have y2 : (ε/hh 2 q)^2 ≤ 1+12*ε := by
    have := pow_le_pow_left₀ (by linarith [x2.1]) x2.2.1 2
    nlinarith
  have k := kap_nonneg hL
  have xg := x_ge e0 e1 hq n
  generalize (ε/hh 2 q)^2 = Y at *
  generalize mu 2 q = M at *
  generalize ε/hh (n+2) q = x at *
  have z1 : M*Y ≤ 1+12*ε := by nlinarith
  have z2 : 1-4*ε ≤ M*Y := by nlinarith
  have z3 : |M*Y-1| ≤ 12*ε := by rw [abs_le]; constructor <;> linarith
  have z4 : kap L*ε*(M*Y) ≤ kap L*ε*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have z5 : |mu (n+2) q*x^2-1| ≤ (2*kap L+12)*ε := by
    calc _ = |(mu (n+2) q*x^2-M*Y)+(M*Y-1)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (c.trans z4) z3)
      _ = _ := by ring
  have xs : 1 ≤ x^2 := one_le_pow₀ xg
  have id : mu (n+2) q-1/x^2 = (mu (n+2) q*x^2-1)/x^2 := by field_simp
  rw [id,abs_div,abs_of_pos (show 0 < x^2 by linarith)]
  exact (div_le_self (abs_nonneg _) xs).trans z5

omit e1 in
lemma mu_le (n : ℕ) : 0 ≤ mu (n+1) q ∧ mu (n+1) q ≤ 1 := by
  refine ⟨Ex_nonneg fun g _ => Mf_nonneg (q0 hq) g,?_⟩
  rw [← mean_F n]
  exact Ex_mono fun g _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (qf_01 (q0 hq) (q1 e0 hq) g).2

/-- *Step 4*, first part: E[C_{m+1,0}q^F] = 4/x_m⁴ + O(ε). -/
lemma c_near {L : ℝ} (hL : 0 ≤ L) (n : ℕ) (hn : ε*n ≤ L) :
    |Ex (n+3) (Cf (n+3) 0 q)-4*(1/(ε/hh (n+2) q)^2)^2| ≤ (16*kap L+112)*ε := by
  have h0 := q0 hq
  have h1 := q1 e0 hq
  have a := mu_near e0 e1 hq hL n hn
  have m := mu_le e0 hq (n+1)
  have xg := x_ge e0 e1 hq n
  have b : 4*mu (n+2) q^2 ≤ Ex (n+3) (Cf (n+3) 0 q) ∧
      Ex (n+3) (Cf (n+3) 0 q) ≤ 4*mu (n+2) q^2+16*ε := by
    cases n with
    | zero =>
      rw [show Ex (0+3) (Cf (0+3) 0 q) = 4*mu 2 q^2 from (four_c_two q).2]
      exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    | succ n =>
      have f := four_c h0 h1 (n+1)
      have m' := mu_le e0 hq (n+1)
      have l := (lift_loss e0 hq (n := n) (Mf_V q) fun g _ => Mf_nonneg h0 g).2
      rw [← Ex_congr fun g hg => Mf_lift q hg] at l
      change mu (n+2) q-mu (n+3) q ≤ 4*ε*mu (n+2) q at l
      change 0 ≤ mu (n+3) q ∧ mu (n+3) q ≤ 1 at m
      refine ⟨f.1,f.2.trans ?_⟩
      show 4*mu (n+2) q*mu (n+3) q ≤ 4*mu (n+3) q^2+16*ε
      have l' : mu (n+2) q ≤ mu (n+3) q+4*ε := by
        have := mul_le_mul_of_nonneg_left m'.2 (show 0 ≤ 4*ε by positivity)
        change 4*ε*mu (n+2) q ≤ _ at this
        linarith
      have t1 := mul_le_mul_of_nonneg_right l' m.1
      have t2 := mul_le_mul_of_nonneg_left m.2 (show 0 ≤ 4*ε by positivity)
      linarith
  change 0 ≤ mu (n+2) q ∧ mu (n+2) q ≤ 1 at m
  have y : 1/(ε/hh (n+2) q)^2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ xg)
  have y0 : 0 ≤ 1/(ε/hh (n+2) q)^2 := by positivity
  generalize 1/(ε/hh (n+2) q)^2 = z at *
  generalize mu (n+2) q = M at *
  have s : |M^2-z^2| ≤ (2*kap L+12)*ε*2 := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    refine mul_le_mul a ?_ (abs_nonneg _) ((abs_nonneg _).trans a)
    rw [abs_of_nonneg (by linarith)]; linarith
  have s' := abs_le.1 s
  rw [abs_le]
  constructor <;> linarith [b.1,b.2,s'.1,s'.2]

/-- *Step 4*: E[C_{n,k}q^F] = 4/(x_m²x_n²) + O(ε), with m = a + 2 = n − k − 1. -/
lemma cn_near {L : ℝ} (hL : 0 ≤ L) (a k : ℕ) (hn : ε*((a+1+k+2:ℕ):ℝ) ≤ L) :
    |Ex (a+1+k+2) (Cf (a+1+k+2) k q)-4*(1/(ε/hh (a+2) q)^2*(1/(ε/hh (a+1+k+2) q)^2))| ≤
      (20*kap L+140)*ε := by
  have h0 := q0 hq
  have nn : (0:ℝ) ≤ a ∧ (0:ℝ) ≤ k := ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  push_cast at hn
  have ha : ε*a ≤ L := le_trans (mul_le_mul_of_nonneg_left (by linarith) e0.le) hn
  have hk : ε*k ≤ L := le_trans (mul_le_mul_of_nonneg_left (by linarith) e0.le) hn
  have c := chain e0 e1 hq (R := fun j => Cf j (j-(a+3)) q) hL (a+1) (fun i => Cf_V _ q)
    (fun i g _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (fun i w hw => by
      have e : a+1+i+3-(a+3) = (a+1+i+2-(a+3))+1 := by omega
      show Cf (a+1+i+3) (a+1+i+3-(a+3)) q w = _
      rw [e]; exact Cf_lift _ q hw) k hk
  have i1 : a+1+k+2-(a+3) = k := by omega
  have i2 : a+1+2-(a+3) = 0 := by omega
  beta_reduce at c
  rw [i1,i2] at c
  have d := c_near e0 e1 hq hL a ha
  have x1 := x_ge e0 e1 hq a
  have x2 := x_ge e0 e1 hq (a+1+k)
  have x3 := x_mono e0 e1 hq (a+1) k
  have x4 := x_mono e0 e1 hq a 1
  have x5 : ε/hh (a+3) q ≤ ε/hh (a+2) q*(1+3*ε) := by
    have := mul_le_mul_of_nonneg_left (hh_incr e0 e1 hq a).2 e0.le
    have e : ε*(1/hh (a+3) q-1/hh (a+2) q) = ε/hh (a+3) q-ε/hh (a+2) q := by ring
    rw [e] at this
    have := mul_le_mul_of_nonneg_right x1 e0.le
    nlinarith
  have k0 := kap_nonneg hL
  have c4 : 0 ≤ Ex (a+3) (Cf (a+3) 0 q) ∧ Ex (a+3) (Cf (a+3) 0 q) ≤ 4 := by
    refine ⟨Ex_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _),?_⟩
    have := mean_C a 0
    rw [← this]
    exact Ex_mono fun g _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (qf_01 h0 (q1 e0 hq) g).2
  change |_*(ε/hh (a+1+k+2) q)^2-Ex (a+3) (Cf (a+3) 0 q)*(ε/hh (a+3) q)^2| ≤
    kap L*ε*(Ex (a+3) (Cf (a+3) 0 q)*(ε/hh (a+3) q)^2) at c
  change ε/hh (a+3) q ≤ ε/hh (a+1+k+2) q at x3
  change ε/hh (a+2) q ≤ ε/hh (a+3) q at x4
  generalize Ex (a+1+k+2) (Cf (a+1+k+2) k q) = r at *
  generalize Ex (a+3) (Cf (a+3) 0 q) = s at *
  generalize ε/hh (a+2) q = x at *
  generalize ε/hh (a+3) q = y at *
  generalize ε/hh (a+1+k+2) q = z at *
  have z2 : 0 < z^2 := by positivity
  have xx : 0 < x^2 := by positivity
  have yz : y^2 ≤ z^2 := pow_le_pow_left₀ (by linarith) x3 2
  have xy : x^2 ≤ y^2 := pow_le_pow_left₀ (by linarith) x4 2
  have yx : y^2 ≤ x^2*(1+7*ε) := by
    have := pow_le_pow_left₀ (by linarith) x5 2
    have t : (1+3*ε)^2 ≤ 1+7*ε := by nlinarith
    have := mul_le_mul_of_nonneg_left t (sq_nonneg x)
    linarith [mul_pow x (1+3*ε) 2]
  have w0 : 0 ≤ 1/x^2 := by positivity
  have w1 : 1/x^2 ≤ 1 := (div_le_one xx).2 (one_le_pow₀ x1)
  have wx : 1/x^2*x^2 = 1 := by field_simp
  generalize 1/x^2 = w at *
  have b1 : |r*z^2-s*y^2| ≤ 4*kap L*ε*z^2 := by
    refine c.trans ?_
    have := mul_le_mul c4.2 yz (sq_nonneg _) (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ kap L*ε by positivity)
    linarith
  have b2 : |s*y^2-4*w^2*y^2| ≤ (16*kap L+112)*ε*z^2 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul d yz (sq_nonneg _) (by positivity)
  have b3 : |4*w^2*y^2-4*w| ≤ 28*ε*z^2 := by
    have l : 4*w^2*x^2 = 4*w := by rw [show 4*w^2*x^2 = 4*w*(w*x^2) by ring,wx,mul_one]
    have ww : 0 ≤ 4*w^2 := by positivity
    have u1 := mul_le_mul_of_nonneg_left xy ww
    have u2 := mul_le_mul_of_nonneg_left yx ww
    have u3 : 28*ε*w ≤ 28*ε*z^2 :=
      mul_le_mul_of_nonneg_left (w1.trans (one_le_pow₀ x2)) (by positivity)
    have u4 : 4*w^2*(x^2*(1+7*ε)) = 4*w+28*ε*w := by
      rw [show 4*w^2*(x^2*(1+7*ε)) = 4*w^2*x^2*(1+7*ε) by ring,l]; ring
    have : 0 ≤ 28*ε*z^2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have id : r-4*(w*(1/z^2)) = ((r*z^2-s*y^2)+(s*y^2-4*w^2*y^2)+(4*w^2*y^2-4*w))/z^2 := by field_simp; ring
  rw [id,abs_div,abs_of_pos z2,div_le_iff₀ z2]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add b1 b2) b3).trans_eq ?_)
  ring
end par

/-- **Theorem D (uniform law)**: for n ≥ k + 3 and 0 ≤ λ ≤ Λ,
|E[C_{n,k}e^{−λF_n/n}] − 4(1 + 2λ)^{−2}(1 + 2(1 − k/n)λ)^{−2}| ≤ C_Λ/n. -/
theorem theorem_D {L : ℝ} (hL : 0 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, k+3 ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ L →
    |Ex n (fun g => (cx n k g:ℝ)*Real.exp (-t*fx n g/n))-
      4*(1/((1+2*t)^2*(1+2*(1-k/n)*t)^2))| ≤ C/n := by
  have k0 := kap_nonneg hL
  refine ⟨128*L+L*(20*kap L+140+8*(10+32*L)),by positivity,fun n k hn t t0 t1 => ?_⟩
  have np : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have kn : (k:ℝ)/n ≤ 1 := (div_le_one np).2 (by exact_mod_cast (by omega : k ≤ n))
  have kp : (0:ℝ) ≤ k/n := by positivity
  obtain ⟨ε,he⟩ : ∃ ε, ε = t/n := ⟨_,rfl⟩
  obtain ⟨a,hh'⟩ : ∃ a, n = a+1+k+2 := ⟨n-k-3,by omega⟩
  have en : ε*n = t := by rw [he]; field_simp
  have F : ∀ g : Pn n, (cx n k g:ℝ)*Real.exp (-t*fx n g/n) = Cf n k (Real.exp (-ε)) g := fun g => by
    unfold Cf
    rw [← Real.exp_nat_mul,he]; congr 2; ring
  have P : (1:ℝ) ≤ (1+2*t)^2*(1+2*(1-k/n)*t)^2 := by
    have a : 1 ≤ (1+2*t)^2 := one_le_pow₀ (by linarith)
    have b : 1 ≤ (1+2*(1-k/n)*t)^2 := one_le_pow₀ (by nlinarith [mul_nonneg (sub_nonneg.2 kn) t0])
    nlinarith
  have c4 : 0 ≤ Ex n (fun g => (cx n k g:ℝ)*Real.exp (-t*fx n g/n)) ∧
      Ex n (fun g => (cx n k g:ℝ)*Real.exp (-t*fx n g/n)) ≤ 4 := by
    refine ⟨Ex_nonneg fun g _ => by positivity,?_⟩
    have := mean_C a k
    rw [show a+k+3 = n by omega] at this
    rw [← this]
    refine Ex_mono fun g _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul,neg_div,neg_nonpos]; positivity
  have r4 : 0 ≤ 4*(1/((1+2*t)^2*(1+2*(1-k/n)*t)^2)) ∧ 4*(1/((1+2*t)^2*(1+2*(1-k/n)*t)^2)) ≤ 4 :=
    ⟨by positivity,by linarith [(div_le_one (by positivity)).2 P]⟩
  rw [le_div_iff₀ np]
  by_cases big : 1/16 < ε
  · have a1 : |Ex n (fun g => (cx n k g:ℝ)*Real.exp (-t*fx n g/n))-
        4*(1/((1+2*t)^2*(1+2*(1-k/n)*t)^2))| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith [c4.1,c4.2,r4.1,r4.2]
    have a2 : (n:ℝ) ≤ 16*L := by nlinarith
    have := mul_le_mul a1 a2 np.le (by norm_num)
    have : 0 ≤ L*(20*kap L+140+8*(10+32*L)) := by positivity
    linarith
  rcases t0.eq_or_lt with z | tp
  · rw [← z]
    have m := mean_C a k
    rw [show a+k+3 = n by omega] at m
    rw [Ex_congr (f' := fun g => (cx n k g:ℝ)) fun g _ => by simp]
    change Ex n (fun g => (cx n k g:ℝ)) = 4 at m
    rw [m]
    norm_num
    positivity
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ 1/16 := not_lt.1 big
  have nL : ε*n ≤ L := en.trans_le t1
  have c := cn_near (q := Real.exp (-ε)) e0 e1 rfl hL a k (by rw [← hh']; exact nL)
  have nc : (n:ℝ) = a+1+k+2 := by rw [hh']; push_cast; ring
  have a0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
  have k1 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have xa := x_near (q := Real.exp (-ε)) e0 e1 rfl a
    (le_trans (mul_le_mul_of_nonneg_left (by linarith) e0.le) nL)
  have xn := x_near (q := Real.exp (-ε)) e0 e1 rfl (a+1+k)
    (le_trans (mul_le_mul_of_nonneg_left (by push_cast; linarith) e0.le) nL)
  have ga := x_ge (q := Real.exp (-ε)) e0 e1 rfl a
  have gn := x_ge (q := Real.exp (-ε)) e0 e1 rfl (a+1+k)
  rw [← hh'] at c xn gn
  rw [Ex_congr fun g _ => F g]
  have eA : 1+2*(1-k/n)*t = 1+2*ε*((a:ℝ)+2)+2*ε := by
    rw [← en]; field_simp; rw [nc]; ring
  have eB : 1+2*t = 1+2*ε*(((a+1+k:ℕ):ℝ)+2) := by
    rw [← en,nc]; push_cast; ring
  have A1 : 1 ≤ 1+2*(1-(k:ℝ)/n)*t := by nlinarith [mul_nonneg (sub_nonneg.2 kn) t0]
  have B1 : 1 ≤ 1+2*t := by linarith
  rw [← eB] at xn
  have xa' : |ε/hh (a+2) (Real.exp (-ε))-(1+2*(1-k/n)*t)| ≤ (6+16*L)*ε := by
    rw [eA]
    have := abs_le.1 xa
    rw [abs_le]
    constructor <;> linarith [this.1,this.2]
  generalize 1+2*(1-(k:ℝ)/n)*t = A at *
  generalize 1+2*t = B at *
  generalize ε/hh (a+2) (Real.exp (-ε)) = x at *
  generalize ε/hh n (Real.exp (-ε)) = y at *
  have u := inv_sq ga A1
  have v := inv_sq gn B1
  have x0 : 0 ≤ 1/x^2 ∧ 1/x^2 ≤ 1 := ⟨by positivity,(div_le_one (by positivity)).2 (one_le_pow₀ ga)⟩
  have b0 : 0 ≤ 1/B^2 ∧ 1/B^2 ≤ 1 := ⟨by positivity,(div_le_one (by positivity)).2 (one_le_pow₀ B1)⟩
  have w : |1/x^2*(1/y^2)-1/(B^2*A^2)| ≤ 2*((10+32*L)*ε) := by
    have id : 1/x^2*(1/y^2)-1/(B^2*A^2) = 1/x^2*(1/y^2-1/B^2)+1/B^2*(1/x^2-1/A^2) := by
      rw [show 1/(B^2*A^2) = 1/B^2*(1/A^2) by rw [one_div_mul_one_div]]; ring
    rw [id]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg x0.1,abs_of_nonneg b0.1]
    have s1 := mul_le_of_le_one_left (abs_nonneg (1/y^2-1/B^2)) x0.2
    have s2 := mul_le_of_le_one_left (abs_nonneg (1/x^2-1/A^2)) b0.2
    linarith
  have fin : |Ex n (Cf n k (Real.exp (-ε)))-4*(1/(B^2*A^2))| ≤ (20*kap L+140+8*(10+32*L))*ε := by
    calc _ = |(Ex n (Cf n k (Real.exp (-ε)))-4*(1/x^2*(1/y^2)))+4*(1/x^2*(1/y^2)-1/(B^2*A^2))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
        linarith
  have := mul_le_mul_of_nonneg_right fin np.le
  have h2 := mul_le_mul_of_nonneg_left nL (show 0 ≤ 20*kap L+140+8*(10+32*L) by positivity)
  linarith

#print axioms theorem_D
end Kol.Rg
