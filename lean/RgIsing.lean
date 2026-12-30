import RgDia

/-!
# structure/decoding-group-random-elements, §3: Theorem B

The law of the number of flipped quartets under the kernel law: the exact generating function, its growth
rate with error bound, the tilted law at the two end vertices, and the critical value a = 1.2187….
-/

namespace Kol.Rg
open Finset Filter
open scoped Topology
open Kol.Fx

/-! ### The partition function with given ends -/

/-- The values on D_m with a at p, b at q and ρ inside. -/
def ends {m : ℕ} (a b : Bool) (ρ : Inn m → Bool) : Vx m → Bool
  | .inl false => a
  | .inl true => b
  | .inr x => ρ x

/-- The sum of the products of the edge weights over the values at the inner vertices. -/
noncomputable def Zb (m : ℕ) (w : Bool → Bool → ℝ) (a b : Bool) : ℝ :=
  ∑ ρ : Inn m → Bool, ∏ u : St (2*m), w (ends a b ρ (src m u)) (ends a b ρ (tgt m u))

lemma sum_Vx (m : ℕ) (f : (Vx m → Bool) → ℝ) : ∑ σ, f σ = ∑ a, ∑ b, ∑ ρ, f (ends a b ρ) := by
  let e : (Vx m → Bool) ≃ (Bool×Bool)×(Inn m → Bool) :=
    ⟨fun σ => ((σ (.inl false),σ (.inl true)),fun x => σ (.inr x)),fun t => ends t.1.1 t.1.2 t.2,
      fun σ => by funext x; rcases x with (_ | _) | x <;> rfl,fun _ => rfl⟩
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]; rfl

lemma prod_co {n : ℕ} (f : St (n+1) → ℝ) : ∏ u, f u = ∏ c, ∏ u, f (co c u) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Bool).prod_comp,Fintype.prod_prod_type]; rfl

lemma ends_emb {m : ℕ} (a b : Bool) (ρ : Inn (m+1) → Bool) (i j : Bool) :
    ends a b ρ ∘ emb i j = ends (if j then ρ (.inl i) else a) (if j then b else ρ (.inl i))
      fun x => ρ (.inr (i,j,x)) := by
  funext x
  rcases x with (_ | _) | x <;> cases j <;> rfl

/-- D_{m+1} is built from four copies of D_m. -/
lemma Zb_succ (m : ℕ) (w : Bool → Bool → ℝ) (a b : Bool) :
    Zb (m+1) w a b = (∑ z, Zb m w a z*Zb m w z b)^2 := by
  classical
  let e : (Inn (m+1) → Bool) ≃ (Bool → Bool)×(Bool → Bool → Inn m → Bool) :=
    ⟨fun ρ => (fun i => ρ (.inl i),fun i j x => ρ (.inr (i,j,x))),
      fun t x => match x with | .inl i => t.1 i | .inr (i,j,x) => t.2 i j x,
      fun ρ => by funext x; rcases x with i | ⟨i,j,x⟩ <;> rfl,fun _ => rfl⟩
  let F : Bool → Bool → Bool → (Inn m → Bool) → ℝ := fun z _ j ρ => ∏ u : St (2*m),
    w (ends (if j then z else a) (if j then b else z) ρ (src m u))
      (ends (if j then z else a) (if j then b else z) ρ (tgt m u))
  have h : Zb (m+1) w a b = ∑ t : (Bool → Bool)×(Bool → Bool → Inn m → Bool),
      ∏ i, ∏ j, F (t.1 i) i j (t.2 i j) := by
    rw [Zb,← e.symm.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    refine (prod_co (n := 2*m+1) _).trans (prod_congr rfl fun i _ => ?_)
    refine (prod_co (n := 2*m) _).trans (prod_congr rfl fun j _ => ?_)
    refine prod_congr rfl fun u _ => ?_
    have q := ends_emb a b (e.symm t) i j
    exact congrArg₂ w (congrFun q (src m u)) (congrFun q (tgt m u))
  have g : ∀ z : Bool → Bool, ∑ ρ : Bool → Bool → Inn m → Bool, ∏ i, ∏ j, F (z i) i j (ρ i j) =
      ∏ i, ∏ j, ∑ ρ, F (z i) i j ρ := fun z => by
    have x := Fintype.prod_sum (fun (i : Bool) (ρ : Bool → Inn m → Bool) => ∏ j, F (z i) i j (ρ j))
    rw [← x]
    refine prod_congr rfl fun i _ => ?_
    exact (Fintype.prod_sum fun (j : Bool) (ρ : Inn m → Bool) => F (z i) i j ρ).symm
  rw [h,Fintype.sum_prod_type,sum_congr rfl fun z _ => g z,
    ← Fintype.prod_sum fun (i : Bool) (z : Bool) => ∏ j, ∑ ρ, F z i j ρ]
  have k : ∀ i z, ∏ j, ∑ ρ, F z i j ρ = Zb m w a z*Zb m w z b := fun i z => by
    rw [Fintype.prod_bool,mul_comm]; rfl
  rw [prod_congr rfl fun i _ => sum_congr rfl fun z _ => k i z,prod_const,card_univ,Fintype.card_bool]

/-! ### The numbers τ_k -/

/-- **τ_k**: τ₀ = τ, τ_{k+1} = 2 log cosh τ_k. -/
noncomputable def tk (τ : ℝ) : ℕ → ℝ
  | 0 => τ
  | k+1 => 2*Real.log (Real.cosh (tk τ k))

/-- The sign s_a s_b. -/
def ss (a b : Bool) : ℝ := if a = b then 1 else -1
/-- The coupling after m steps: −τ, then τ_m. -/
noncomputable def cp (τ : ℝ) (m : ℕ) : ℝ := if m = 0 then -τ else tk τ m

lemma cosh_cp (τ : ℝ) (m : ℕ) : Real.cosh (cp τ m) = Real.cosh (tk τ m) := by
  unfold cp; split_ifs with h
  · subst h; exact Real.cosh_neg τ
  · rfl
lemma exp_tk (τ : ℝ) (m : ℕ) : Real.exp (tk τ (m+1)/2) = Real.cosh (tk τ m) := by
  rw [tk,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_log (Real.cosh_pos _)]

/-- The weight e^τ of a cut edge. -/
noncomputable def wt (τ : ℝ) (a b : Bool) : ℝ := if a = b then 1 else Real.exp τ

/-- The exponent of the common factor. -/
noncomputable def Lm (τ : ℝ) (m : ℕ) : ℝ :=
  4^m*τ/2+1/2*∑ k ∈ range m, 4^(m-1-k)*tk τ (k+1)
lemma Lm_succ (τ : ℝ) (m : ℕ) : Lm τ (m+1) = 4*Lm τ m+tk τ (m+1)/2 := by
  have : ∑ k ∈ range m, (4:ℝ)^(m-k)*tk τ (k+1) = 4*∑ k ∈ range m, 4^(m-1-k)*tk τ (k+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [show m-k = m-1-k+1 by have := mem_range.1 hk; omega,pow_succ]; ring
  unfold Lm
  rw [sum_range_succ,Nat.add_sub_cancel,this,Nat.sub_self]; ring

/-- The partition function with given ends. -/
theorem Zb_eq (τ : ℝ) (m : ℕ) (a b : Bool) : Zb m (wt τ) a b =
    2^Fintype.card (Inn m)*(Real.exp (Lm τ m)*Real.exp (cp τ m/2*ss a b)) := by
  induction m generalizing a b with
  | zero =>
    have h : Zb 0 (wt τ) a b = wt τ a b := by
      show ∑ ρ : Empty → Bool, ∏ u : St 0, wt τ a b = _
      rw [Fintype.sum_unique,Fintype.prod_unique]
    have c : Fintype.card (Inn 0) = 0 := rfl
    rw [h,c,pow_zero,one_mul,← Real.exp_add,wt,ss,Lm,cp,ite_eq_left rfl]
    simp only [range_zero,sum_empty]
    split_ifs
    · refine Real.exp_zero.symm.trans (congrArg Real.exp ?_); ring
    · congr 1; ring
  | succ m ih =>
    have c : Fintype.card (Inn (m+1)) = 2+4*Fintype.card (Inn m) := by
      show Fintype.card (Bool ⊕ (Bool×Bool×Inn m)) = _
      rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]; ring
    have x := exp_tk τ m
    rw [← cosh_cp,Real.cosh_eq] at x
    have l : Real.exp (Lm τ (m+1)) = Real.exp (Lm τ m)^4*Real.exp (tk τ (m+1)/2) := by
      rw [Lm_succ,Real.exp_add,← Real.exp_nat_mul]; norm_num
    have p1 : Real.exp (cp τ m/2)*Real.exp (cp τ m/2) = Real.exp (cp τ m) := by
      rw [← Real.exp_add]; congr 1; ring
    have p2 : Real.exp (-(cp τ m/2))*Real.exp (-(cp τ m/2)) = Real.exp (-cp τ m) := by
      rw [← Real.exp_add]; congr 1; ring
    have p3 : Real.exp (cp τ m/2)*Real.exp (-(cp τ m/2)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have q3 : Real.exp (tk τ (m+1)/2)*Real.exp (-(tk τ (m+1)/2)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    rw [Zb_succ,Fintype.sum_bool]
    simp only [ih]
    rw [c,l,pow_add,pow_mul',show cp τ (m+1) = tk τ (m+1) from ite_eq_right (Nat.succ_ne_zero m)]
    generalize Real.exp (Lm τ m) = L
    generalize (2:ℝ)^Fintype.card (Inn m) = P
    have key : ∀ a b, (Real.exp (cp τ m/2*ss a true)*Real.exp (cp τ m/2*ss true b)+
        Real.exp (cp τ m/2*ss a false)*Real.exp (cp τ m/2*ss false b))^2 =
        4*(Real.exp (tk τ (m+1)/2)*Real.exp (tk τ (m+1)/2*ss a b)) := fun a b => by
      cases a <;> cases b <;> simp only [ss,ite_true,ite_false,mul_one,mul_neg,Bool.false_eq_true,
        reduceCtorEq]
      · rw [p1,p2]; rw [x]; ring
      · rw [mul_comm (Real.exp (-(cp τ m/2))),p3,q3]; norm_num
      · rw [mul_comm (Real.exp (-(cp τ m/2))),p3,q3]; norm_num
      · rw [p1,p2]; rw [x]; ring
    linear_combination (P*L)^4*key a b

lemma wt_cuts (τ : ℝ) (m : ℕ) (σ : Vx m → Bool) :
    Real.exp (τ*cuts m σ) = ∏ u : St (2*m), wt τ (σ (src m u)) (σ (tgt m u)) := by
  have : ∀ u, wt τ (σ (src m u)) (σ (tgt m u)) = if cut' m σ u = true then Real.exp τ else 1 :=
    fun u => by
      unfold wt cut'
      cases σ (src m u) <;> cases σ (tgt m u) <;> simp
  rw [prod_congr rfl fun u _ => this u,prod_ite,prod_const,prod_const_one,mul_one,
    ← Real.exp_nat_mul,mul_comm]; rfl

/-- The tilted sums with a weight on the two end vertices. -/
lemma tilt_ends (τ : ℝ) (m : ℕ) (f : Bool → Bool → ℝ) :
    ∑ σ : Vx m → Bool, f (σ (.inl false)) (σ (.inl true))*Real.exp (τ*cuts m σ) =
    2^Fintype.card (Inn m)*Real.exp (Lm τ m)*∑ a, ∑ b, f a b*Real.exp (cp τ m/2*ss a b) := by
  rw [sum_Vx,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have : ∑ ρ : Inn m → Bool, f a b*Real.exp (τ*cuts m (ends a b ρ)) = f a b*Zb m (wt τ) a b := by
    rw [Zb,mul_sum]
    exact sum_congr rfl fun ρ _ => by rw [wt_cuts]
  refine this.trans ?_
  rw [Zb_eq]; ring

/-- The mean of e^{τY_m} under the kernel law. -/
noncomputable def EY (m : ℕ) (τ : ℝ) : ℝ :=
  (∑ p ∈ Ker (2*m+2), Real.exp (τ*Yq m p))/#(Ker (2*m+2))

lemma EY_eq (m : ℕ) (τ : ℝ) : EY m τ = Real.exp (Lm τ m)*Real.cosh (tk τ m/2) := by
  have h := tilt_ends τ m fun _ _ => 1
  simp only [one_mul] at h
  have c : Real.cosh (tk τ m/2) = Real.cosh (cp τ m/2) := by
    unfold cp; split_ifs with h
    · subst h; rw [neg_div,Real.cosh_neg]; rfl
    · rfl
  rw [EY,theorem_A_law m fun k => Real.exp (τ*k),h,c,Real.cosh_eq,Fintype.card_sum,Fintype.card_bool]
  simp only [Fintype.sum_bool,ss,ite_true,ite_false,mul_one,mul_neg,Bool.false_eq_true,reduceCtorEq]
  have : (2:ℝ)^Fintype.card (Inn m) ≠ 0 := by positivity
  rw [pow_add]; field_simp; ring

/-- **Theorem B, formula (3).** -/
theorem theorem_B (m : ℕ) (τ : ℝ) : Real.log (EY m τ) =
    4^m*τ/2+1/2*∑ k ∈ range m, 4^(m-1-k)*tk τ (k+1)+Real.log (Real.cosh (tk τ m/2)) := by
  rw [EY_eq,Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',Real.log_exp]; rfl

/-- **Theorem B, the ends**: Pr(σ(p) ≠ σ(q)) = 1/(1+e^{τ_m}) under the tilted law, m ≥ 1. -/
theorem theorem_B_ends (m : ℕ) (hm : 1 ≤ m) (τ : ℝ) :
    (∑ σ : Vx m → Bool, (if σ (.inl false) ≠ σ (.inl true) then 1 else 0)*Real.exp (τ*cuts m σ))/
      ∑ σ : Vx m → Bool, Real.exp (τ*cuts m σ) = 1/(1+Real.exp (tk τ m)) := by
  have h := tilt_ends τ m fun _ _ => 1
  simp only [one_mul] at h
  have g := tilt_ends τ m fun a b => if a ≠ b then 1 else 0
  rw [h,g,mul_div_mul_left _ _ (by positivity),cp,ite_eq_right (by omega)]
  have e : Real.exp (tk τ m) = Real.exp (tk τ m/2)*Real.exp (tk τ m/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (tk τ m/2)
  simp only [Fintype.sum_bool,ss,ite_true,ite_false,mul_one,mul_neg,Bool.false_eq_true,reduceCtorEq,
    ne_eq,not_true_eq_false,not_false_eq_true,zero_mul,one_mul]
  rw [Real.exp_neg,e]
  field_simp
  ring

/-! ### The growth rate -/

lemma lc_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg (Real.one_le_cosh x)
lemma lc_le (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos x),← Real.cosh_abs,Real.cosh_eq]
  have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg x))
  linarith
lemma tk_nonneg (τ : ℝ) (k : ℕ) : 0 ≤ tk τ (k+1) := mul_nonneg (by norm_num) (lc_nonneg _)
lemma tk_abs (τ : ℝ) (k : ℕ) : |tk τ k| ≤ 2^k*|τ| := by
  induction k with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ k ih =>
    rw [abs_of_nonneg (tk_nonneg τ k),pow_succ]
    have := lc_le (tk τ k)
    show 2*Real.log _ ≤ _
    linarith

/-- **f(τ)** = ½Σ_{k≥1} 4^{−k}τ_k. -/
noncomputable def fB (τ : ℝ) : ℝ := 1/2*∑' k : ℕ, tk τ (k+1)/4^(k+1)

lemma term_le (τ : ℝ) (k : ℕ) : tk τ (k+1)/4^(k+1) ≤ |τ|/2*(1/2)^k := by
  have h := (le_abs_self _).trans (tk_abs τ (k+1))
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,div_pow,one_pow,pow_succ]
  field_simp
lemma term_nonneg (τ : ℝ) (k : ℕ) : 0 ≤ tk τ (k+1)/4^(k+1) := div_nonneg (tk_nonneg τ k) (by positivity)
lemma summ (τ : ℝ) : Summable fun k : ℕ => tk τ (k+1)/4^(k+1) :=
  Summable.of_nonneg_of_le (term_nonneg τ) (term_le τ)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- **Theorem B, the rate**, with error at most 2^{−m−1}|τ|. -/
theorem theorem_B_rate (m : ℕ) (τ : ℝ) :
    |Real.log (EY m τ)/4^m-(τ/2+fB τ)| ≤ |τ|/2^(m+1) := by
  have s := (summ τ).sum_add_tsum_nat_add m
  have t0 : 0 ≤ ∑' k, tk τ (k+m+1)/4^(k+m+1) := tsum_nonneg fun k => term_nonneg τ (k+m)
  have t1 : ∑' k, tk τ (k+m+1)/4^(k+m+1) ≤ |τ|/2^m := by
    have g := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
      (|τ|/2*(1/2)^m)
    have := Summable.tsum_le_tsum (fun k => (term_le τ (k+m)).trans (le_of_eq
      (show |τ|/2*(1/2)^(k+m) = |τ|/2*(1/2)^m*(1/2)^k by rw [pow_add]; ring)))
      ((summable_nat_add_iff m).2 (summ τ)) g.summable
    rw [g.tsum_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [div_pow,one_pow]; field_simp; norm_num
  have l0 := lc_nonneg (tk τ m/2)
  have l1 : Real.log (Real.cosh (tk τ m/2))/4^m ≤ |τ|/2^(m+1) := by
    rw [div_le_iff₀ (by positivity)]
    refine (lc_le _).trans ?_
    rw [abs_div,abs_two]
    have := tk_abs τ m
    refine (div_le_div_of_nonneg_right this (by norm_num)).trans (le_of_eq ?_)
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,pow_succ]; field_simp
  have e : (1/2*∑ k ∈ range m, (4:ℝ)^(m-1-k)*tk τ (k+1))/4^m =
      1/2*∑ k ∈ range m, tk τ (k+1)/4^(k+1) := by
    rw [mul_div_assoc,sum_div]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have : (4:ℝ)^m = 4^(m-1-k)*4^(k+1) := by
      rw [← pow_add]; congr 1; have := mem_range.1 hk; omega
    rw [this,mul_div_mul_left _ _ (by positivity)]
  have q : (4:ℝ)^m*τ/2/4^m = τ/2 := by field_simp
  have u : |τ|/2^m = 2*(|τ|/2^(m+1)) := by rw [pow_succ]; field_simp
  rw [theorem_B,add_div,add_div,e,q,fB,← s,abs_le]
  have l2 : 0 ≤ Real.log (Real.cosh (tk τ m/2))/4^m := div_nonneg l0 (by positivity)
  constructor <;> linarith

theorem theorem_B_lim (τ : ℝ) :
    Tendsto (fun m => Real.log (EY m τ)/4^m) atTop (𝓝 (τ/2+fB τ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
    (g := fun m : ℕ => |τ|/2*(1/2)^m) ?_
  · rw [Real.dist_eq]
    refine (theorem_B_rate m τ).trans (le_of_eq ?_)
    rw [div_pow,one_pow,pow_succ]; field_simp
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (|τ|/2)

#print axioms theorem_B
#print axioms theorem_B_ends
#print axioms theorem_B_rate
#print axioms theorem_B_lim
end Kol.Rg
