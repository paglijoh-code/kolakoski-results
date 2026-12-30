import RgQuart

/-!
# structure/decoding-group-random-elements, §7: Theorem I

The law of the number of fixed vertices at the next level, given the present one. `Sf g` marks the fixed
quartets of g at level h+2, and `rh`, `Cp` are the numbers ρ at the root and the product over Con.
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open GS (sc0 sc1)

/-! ### The product formula -/

/-- Determined nodes: all of them at odd height, one child at even height. -/
def dt : ∀ h : ℕ, (St h → Bool) → Bool
  | 0, S => S fun _ => false
  | h+1, S => if h%2 = 0 then dt h (half false S) && dt h (half true S)
      else dt h (half false S) || dt h (half true S)
/-- **The number ρ** at the root. -/
noncomputable def rh (t : ℝ) : ∀ h : ℕ, (St h → Bool) → (St h → Bool) → ℝ
  | 0, _, c => -(si (c fun _ => false)*Real.tanh t)
  | h+1, S, c => if h%2 = 0 then rh t h (half false S) (half false c)*rh t h (half true S) (half true c)
      else if dt h (half false S) = true ∧ dt h (half true S) = true then
        (rh t h (half false S) (half false c)+rh t h (half true S) (half true c))/
        (1+rh t h (half false S) (half false c)*rh t h (half true S) (half true c))
      else if dt h (half false S) = true then rh t h (half false S) (half false c)
      else rh t h (half true S) (half true c)
/-- **The product over Con**, the nodes of even height ≥ 2 with two determined children. -/
noncomputable def Cp (t : ℝ) : ∀ h : ℕ, (St h → Bool) → (St h → Bool) → ℝ
  | 0, _, _ => 1
  | h+1, S, c => Cp t h (half false S) (half false c)*Cp t h (half true S) (half true c)*
      if h%2 = 1 ∧ dt h (half false S) = true ∧ dt h (half true S) = true then
        1+rh t h (half false S) (half false c)*rh t h (half true S) (half true c) else 1

/-- The number of marked quartets. -/
def nm {h : ℕ} (S : St h → Bool) : ℕ := #{u | S u = true}
lemma nm_half {h : ℕ} (S : St (h+1) → Bool) : nm S = nm (half false S)+nm (half true S) := by
  have a : ∀ {h : ℕ} (S : St h → Bool), (nm S : ℝ) = ∑ u, if S u = true then (1:ℝ) else 0 := fun S => by
    rw [nm,card_filter]; push_cast; rfl
  have e : ∑ u : St (h+1), (if S u = true then (1:ℝ) else 0) =
      ∑ c, ∑ u, if S (co c u) = true then (1:ℝ) else 0 := by
    rw [← (Fin.consEquiv fun _ : Fin (h+1) => Bool).sum_comp,Fintype.sum_prod_type]; rfl
  have : (nm S : ℝ) = nm (half false S)+nm (half true S) := by
    rw [a,a,a,e,Fintype.sum_bool,add_comm]; rfl
  exact_mod_cast this
lemma nm_zero (S : St 0 → Bool) : nm S = if S (fun _ => false) = true then 1 else 0 := by
  rw [nm,card_filter,Fintype.sum_eq_single fun _ => false]
  intro u hu; exact absurd (funext fun i => i.elim0) hu

/-- The weights exp(−ϑs_Q) on the marked quartets. -/
noncomputable def ew (t : ℝ) {h : ℕ} (S c : St h → Bool) : St h → Bool → ℝ :=
  fun u b => if S u = true then Real.exp (-t*(si (c u)*si b)) else 1

/-- **Formula (6)** for the means over the patterns, with the value of ρ. -/
theorem prod_formula (t : ℝ) : ∀ (h : ℕ) (S c : St h → Bool),
    am h (ew t S c) = Real.cosh t^nm S*Cp t h S c ∧
    dm h (ew t S c) = if dt h S = true then am h (ew t S c)*rh t h S c else 0 := by
  intro h
  induction h with
  | zero =>
    intro S c
    rw [am_zero,dm_zero,nm_zero]
    unfold ew Cp dt rh
    have p := (Real.cosh_pos t).ne'
    by_cases s : S (fun _ => false) = true
    · simp only [ite_eq_left s]
      have q : Real.cosh t*Real.tanh t = Real.sinh t := by
        rw [Real.tanh_eq_sinh_div_cosh,mul_div_cancel₀ _ p]
      have s1 := Real.cosh_eq t
      have s2 := Real.sinh_eq t
      cases c fun _ => false
      · constructor
        · norm_num [si]; linarith
        · norm_num [si]
          rw [s1,s2] at q
          linarith
      · constructor
        · norm_num [si]; linarith
        · norm_num [si]
          rw [s1,s2] at q
          linarith
    · simp only [ite_eq_right s]; norm_num
  | succ h ih =>
    intro S c
    have a0 := ih (half false S) (half false c)
    have a1 := ih (half true S) (half true c)
    have p : 0 < am (h+1) (ew t S c) := Em_pos fun w => prod_pos fun u _ => by
      unfold ew; split_ifs
      · exact Real.exp_pos _
      · exact one_pos
    have p0 : 0 < am h (ew t (half false S) (half false c)) := Em_pos fun w => prod_pos fun u _ => by
      unfold ew; split_ifs
      · exact Real.exp_pos _
      · exact one_pos
    have p1 : 0 < am h (ew t (half true S) (half true c)) := Em_pos fun w => prod_pos fun u _ => by
      unfold ew; split_ifs
      · exact Real.exp_pos _
      · exact one_pos
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · have x := am_odd e (ew t S c)
      have y := dm_odd e (ew t S c)
      change _ = am h (ew t (half false S) (half false c))*am h (ew t (half true S) (half true c)) at x
      change _ = dm h (ew t (half false S) (half false c))*dm h (ew t (half true S) (half true c)) at y
      constructor
      · rw [x,a0.1,a1.1,nm_half,Cp,ite_eq_right (fun q => by omega),pow_add]; ring
      · rw [y,x,a0.2,a1.2,dt,rh,ite_eq_left e,ite_eq_left e]
        cases dt h (half false S) <;> cases dt h (half true S) <;> simp
        ring
    · have x := am_even e (ew t S c)
      have y := dm_even e (ew t S c)
      change _ = am h (ew t (half false S) (half false c))*am h (ew t (half true S) (half true c))+
        dm h (ew t (half false S) (half false c))*dm h (ew t (half true S) (half true c)) at x
      change _ = dm h (ew t (half false S) (half false c))*am h (ew t (half true S) (half true c))+
        am h (ew t (half false S) (half false c))*dm h (ew t (half true S) (half true c)) at y
      have e' : ¬ h%2 = 0 := by omega
      rw [a0.2,a1.2] at x y
      by_cases d0 : dt h (half false S) = true
      · by_cases d1 : dt h (half true S) = true
        · rw [ite_eq_left d0,ite_eq_left d1] at x y
          have x' : am (h+1) (ew t S c) = am h (ew t (half false S) (half false c))*
            am h (ew t (half true S) (half true c))*
            (1+rh t h (half false S) (half false c)*rh t h (half true S) (half true c)) := by
            rw [x]; ring
          have nz : 1+rh t h (half false S) (half false c)*rh t h (half true S) (half true c) ≠ 0 :=
            fun q => by rw [q,mul_zero] at x'; exact p.ne' x'
          constructor
          · rw [x',a0.1,a1.1,nm_half,Cp,ite_eq_left ⟨e,d0,d1⟩,pow_add]; ring
          · rw [dt,ite_eq_right e',d0,Bool.true_or,ite_eq_left rfl,rh,ite_eq_right e',
              ite_eq_left ⟨d0,d1⟩,y,x']
            field_simp
        · rw [ite_eq_left d0,ite_eq_right d1] at x y
          constructor
          · rw [x,a0.1,a1.1,nm_half,Cp,ite_eq_right (fun q => d1 q.2.2),pow_add]; ring
          · rw [dt,ite_eq_right e',d0,Bool.true_or,ite_eq_left rfl,rh,ite_eq_right e',
              ite_eq_right (fun q => d1 q.2),ite_eq_left d0,y,x]; ring
      · rw [ite_eq_right d0,zero_mul] at x y
        rw [add_zero] at x
        rw [zero_add] at y
        have r : rh t (h+1) S c = rh t h (half true S) (half true c) := by
          rw [rh,ite_eq_right e',ite_eq_right (fun q => d0 q.1),ite_eq_right d0]
        constructor
        · rw [x,a0.1,a1.1,nm_half,Cp,ite_eq_right (fun q => d0 q.2.1),pow_add]; ring
        · rw [dt,ite_eq_right e',Bool.eq_false_of_not_eq_true d0,Bool.false_or,r,y,x]
          split_ifs <;> ring

/-! ### Moments -/

/-- The product of the signs over the marked quartets. -/
def sw' {h : ℕ} (T : St h → Bool) : St h → Bool → ℝ := fun u b => if T u = true then si b else 1

/-- Fewer than four signs have mean 0. -/
lemma sign_mean : ∀ (h : ℕ) (T : St h → Bool), (am h (sw' T) ≠ 0 → nm T = 0 ∨ 4 ≤ nm T) ∧
    (dm h (sw' T) ≠ 0 → 1+h%2 ≤ nm T) := by
  intro h
  induction h with
  | zero =>
    intro T
    rw [am_zero,dm_zero,nm_zero]
    unfold sw'
    by_cases s : T (fun _ => false) = true
    · simp only [ite_eq_left s]; norm_num [si]
    · simp only [ite_eq_right s]; norm_num
  | succ h ih =>
    intro T
    obtain ⟨a0,b0⟩ := ih (half false T)
    obtain ⟨a1,b1⟩ := ih (half true T)
    rw [nm_half]
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · have x := am_odd e (sw' T)
      have y := dm_odd e (sw' T)
      change _ = am h (sw' (half false T))*am h (sw' (half true T)) at x
      change _ = dm h (sw' (half false T))*dm h (sw' (half true T)) at y
      rw [x,y]
      constructor
      · intro q
        have := a0 (left_ne_zero_of_mul q)
        have := a1 (right_ne_zero_of_mul q)
        omega
      · intro q
        have := b0 (left_ne_zero_of_mul q)
        have := b1 (right_ne_zero_of_mul q)
        omega
    · have x := am_even e (sw' T)
      have y := dm_even e (sw' T)
      change _ = am h (sw' (half false T))*am h (sw' (half true T))+
        dm h (sw' (half false T))*dm h (sw' (half true T)) at x
      change _ = dm h (sw' (half false T))*am h (sw' (half true T))+
        am h (sw' (half false T))*dm h (sw' (half true T)) at y
      rw [x,y]
      constructor
      · intro q
        by_cases z : am h (sw' (half false T))*am h (sw' (half true T)) = 0
        · rw [z,zero_add] at q
          have := b0 (left_ne_zero_of_mul q)
          have := b1 (right_ne_zero_of_mul q)
          omega
        · have := a0 (left_ne_zero_of_mul z)
          have := a1 (right_ne_zero_of_mul z)
          omega
      · intro q
        by_cases z : dm h (sw' (half false T))*am h (sw' (half true T)) = 0
        · rw [z,zero_add] at q
          have := b1 (right_ne_zero_of_mul q)
          omega
        · have := b0 (left_ne_zero_of_mul z)
          omega

/-- The product of the signs at a finite set of at most three quartets has mean 0. -/
lemma set_mean {h : ℕ} (A : Finset (St h)) (h1 : 0 < #A) (h3 : #A < 4) :
    Em h (fun w => ∏ u ∈ A, si (w u)) = 0 := by
  classical
  have e : nm (fun u => decide (u ∈ A)) = #A := by
    rw [nm]; congr 1; ext u; simp
  have a := (sign_mean h fun u => decide (u ∈ A)).1
  rw [e] at a
  have b : am h (sw' fun u => decide (u ∈ A)) = Em h (fun w => ∏ u ∈ A, si (w u)) := by
    rw [am]; congr 1; funext w
    rw [wp]
    unfold sw'
    simp only [decide_eq_true_eq]
    rw [prod_ite,prod_const_one,mul_one]
    congr 1; ext u; simp
  rw [← b]
  by_contra q
  have := a q
  omega

lemma mean_two {h : ℕ} (u v : St h) :
    Em h (fun w => si (w u)*si (w v)) = if u = v then 1 else 0 := by
  classical
  split_ifs with e
  · subst e
    rw [show (fun w : St h → Bool => si (w u)*si (w u)) = fun _ => 1 from funext fun w => si_sq _]
    exact Em_const h 1
  · rw [← set_mean {u,v} (by rw [card_pair e]; norm_num) (by rw [card_pair e]; norm_num)]
    congr 1; funext w; rw [prod_pair e]
lemma mean_one {h : ℕ} (u : St h) : Em h (fun w => si (w u)) = 0 := by
  rw [← set_mean {u} (by rw [card_singleton]; norm_num) (by rw [card_singleton]; norm_num)]
  congr 1; funext w; rw [prod_singleton]
lemma mean_three {h : ℕ} (u v x : St h) : Em h (fun w => si (w u)*si (w v)*si (w x)) = 0 := by
  classical
  by_cases a : u = v
  · subst a
    rw [← mean_one x]; congr 1; funext w; rw [si_sq,one_mul]
  by_cases b : u = x
  · subst b
    rw [← mean_one v]; congr 1; funext w; linear_combination si (w v)*si_sq (w u)
  by_cases c : v = x
  · subst c
    rw [← mean_one u]; congr 1; funext w; linear_combination si (w u)*si_sq (w v)
  have k : #({u,v,x} : Finset (St h)) = 3 := card_eq_three.2 ⟨u,v,x,a,b,c,rfl⟩
  rw [← set_mean {u,v,x} (by omega) (by omega)]
  congr 1; funext w
  rw [prod_insert (by simp [a,b]),prod_pair c,mul_assoc]

/-- The sum of the signs s_Q over the marked quartets. -/
def Xs {h : ℕ} (S c w : St h → Bool) : ℝ := ∑ u with S u = true, si (c u)*si (w u)

lemma X_one {h : ℕ} (S c : St h → Bool) : Em h (Xs S c) = 0 := by
  have := Em_sum (univ.filter fun u => S u = true) h fun u w => si (c u)*si (w u)
  refine this.trans (sum_eq_zero fun u _ => ?_)
  rw [Em_mul,mean_one,mul_zero]
lemma X_two {h : ℕ} (S c : St h → Bool) : Em h (fun w => Xs S c w^2) = nm S := by
  classical
  have e : (fun w => Xs S c w^2) = fun w => ∑ u with S u = true, ∑ v with S v = true,
      si (c u)*si (c v)*(si (w u)*si (w v)) := funext fun w => by
    rw [sq,Xs,sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [e,Em_sum,nm,card_eq_sum_ones]
  push_cast
  refine sum_congr rfl fun u hu => ?_
  rw [Em_sum,sum_eq_single u]
  · rw [Em_mul,mean_two,ite_eq_left rfl,mul_one,si_sq]
  · intro v _ n
    rw [Em_mul,mean_two,ite_eq_right n.symm,mul_zero]
  · exact fun n => absurd hu n
lemma X_three {h : ℕ} (S c : St h → Bool) : Em h (fun w => Xs S c w^3) = 0 := by
  have e : (fun w => Xs S c w^3) = fun w => ∑ u with S u = true, ∑ v with S v = true,
      ∑ x with S x = true, si (c u)*si (c v)*si (c x)*(si (w u)*si (w v)*si (w x)) := funext fun w => by
    rw [pow_succ,sq,Xs,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e,Em_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [Em_sum]
  refine sum_eq_zero fun v _ => ?_
  rw [Em_sum]
  exact sum_eq_zero fun x _ => by rw [Em_mul,mean_three,mul_zero]
lemma X_exp (t : ℝ) {h : ℕ} (S c : St h → Bool) :
    Em h (fun w => Real.exp (-t*Xs S c w)) = Real.cosh t^nm S*Cp t h S c := by
  rw [← (prod_formula t h S c).1,am]
  congr 1; funext w
  rw [wp,Xs,mul_sum,Real.exp_sum]
  unfold ew
  rw [prod_filter]

#print axioms prod_formula
#print axioms X_exp
#print axioms X_two
#print axioms X_three
end Kol.Rg
