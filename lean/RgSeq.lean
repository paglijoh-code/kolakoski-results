import Mathlib

/-!
# structure/decoding-group-random-elements, §5: the sequences behind Theorem D

Real-number lemmas: the recursion for h_j, and chains of lifts.
-/

namespace Kol.Rg

/-- Small relative steps add up. -/
lemma grow {u : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h0 : 0 ≤ u 0) (h : ∀ i, |u (i+1)-u i| ≤ κ*u i) (i : ℕ) :
    |u i-u 0| ≤ (Real.exp (κ*i)-1)*u 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a : u i ≤ Real.exp (κ*i)*u 0 := by have := (abs_le.1 ih).2; linarith
    have b := h i
    have e : Real.exp (κ*i)*(1+κ) ≤ Real.exp (κ*((i+1:ℕ):ℝ)) := by
      rw [show κ*((i+1:ℕ):ℝ) = κ*i+κ by push_cast; ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp κ]) (Real.exp_pos _).le
    have c := mul_le_mul_of_nonneg_right e h0
    have d := mul_le_mul_of_nonneg_left a hκ
    calc _ = |(u (i+1)-u i)+(u i-u 0)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add b ih)
      _ ≤ _ := by linarith

/-- The recursion of Lemma 4(a) gives 2 ≤ 1/h_{j+1} − 1/h_j ≤ 2 + 16ε. -/
lemma incr_of {h : ℕ → ℝ} {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1/16) (p : ∀ i, 0 < h i) (le : ∀ i, h i ≤ ε)
    (a : ∀ i, 2*h i^2 ≤ h i-h (i+1)) (b0 : h 0-h 1 = 2*h 0^2)
    (b : ∀ i, h (i+1)-h (i+2) ≤ 2*h i*h (i+1)) (i : ℕ) :
    2 ≤ 1/h (i+1)-1/h i ∧ 1/h (i+1)-1/h i ≤ 2+16*ε := by
  have rt : ∀ i, (1-2*ε)*h i ≤ h (i+1) := fun i => by
    cases i with
    | zero => nlinarith [p 0,le 0]
    | succ i => nlinarith [b i,mul_le_mul_of_nonneg_right (le i) (p (i+1)).le]
  have p0 := p i
  have p1 := p (i+1)
  have id : 1/h (i+1)-1/h i = (h i-h (i+1))/(h i*h (i+1)) := by field_simp
  rw [id,le_div_iff₀ (mul_pos p0 p1),div_le_iff₀ (mul_pos p0 p1)]
  constructor
  · nlinarith [a i,sq_nonneg (h i)]
  · cases i with
    | zero =>
      have r := rt 0
      have : h 0 ≤ (1+8*ε)*h 1 := by nlinarith [mul_le_mul_of_nonneg_left r (show 0 ≤ 1+8*ε by linarith)]
      have := mul_le_mul_of_nonneg_left this p0.le
      linarith
    | succ i =>
      have r := rt i
      have r' := rt (i+1)
      have q := p i
      have s : h i ≤ (1+8*ε)*h (i+2) := by
        have t : (1-2*ε)*((1-2*ε)*h i) ≤ h (i+2) :=
          (mul_le_mul_of_nonneg_left r (by linarith)).trans r'
        have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ 1+8*ε by linarith)
        have u : 1 ≤ (1+8*ε)*((1-2*ε)*(1-2*ε)) := by nlinarith [mul_pos e0 e0,mul_pos (mul_pos e0 e0) e0]
        have := mul_le_mul_of_nonneg_right u q.le
        linarith
      have := mul_le_mul_of_nonneg_right s p0.le
      have := b i
      nlinarith

/-- x_j = ε/h_j is 1 + 2jε + O(ε). -/
lemma x_of {h : ℕ → ℝ} {ε : ℝ} (e0 : 0 < ε)
    (d : ∀ i, 2 ≤ 1/h (i+1)-1/h i ∧ 1/h (i+1)-1/h i ≤ 2+16*ε) (i : ℕ) :
    2*ε*i ≤ ε/h i-ε/h 0 ∧ ε/h i-ε/h 0 ≤ 2*ε*i+16*ε*(ε*i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : ε/h (i+1) = ε*(1/h (i+1)-1/h i)+ε/h i := by ring
    have a := mul_le_mul_of_nonneg_left (d i).1 e0.le
    have b := mul_le_mul_of_nonneg_left (d i).2 e0.le
    rw [e]; push_cast
    constructor <;> linarith [ih.1,ih.2]

/-- One later step of a chain. -/
lemma step_one {r r' h x x' ε : ℝ} (e1 : ε ≤ 1/16) (p : 0 < h) (le : h ≤ ε) (hr : 0 ≤ r)
    (hx : x = ε/h) (hx' : 2*ε ≤ x'-x ∧ x'-x ≤ (2+16*ε)*ε)
    (s : |r'-r*(1-4*h)| ≤ 24*ε^2*r) : |r'*x'^2-r*x^2| ≤ 200*ε^2*(r*x^2) := by
  have e0 : 0 < ε := p.trans_le le
  have xh : x*h = ε := by rw [hx]; field_simp
  have xp : 0 < x := by rw [hx]; positivity
  obtain ⟨g,hg⟩ : ∃ g, g = (x'-x)/x := ⟨_,rfl⟩
  have x1 : x' = x*(1+g) := by rw [hg]; field_simp; ring
  have g1 : 2*h ≤ g := by
    rw [hg,le_div_iff₀ xp]; linarith [hx'.1]
  have g2 : g ≤ 2*h+16*ε^2 := by
    rw [hg,div_le_iff₀ xp]
    have := mul_le_mul_of_nonneg_left le (show 0 ≤ 16*ε*x by positivity)
    nlinarith [hx'.2]
  have g3 : g ≤ 1/2 := by nlinarith
  have hh : h^2 ≤ ε^2 := pow_le_pow_left₀ p.le le 2
  have m : |(1-4*h)*(1+g)^2-1| ≤ 100*ε^2 := by
    have c : (1-4*h)*(1+g)^2-1 = -(12*h^2+16*h^3)+(1-4*h)*((g-2*h)*(2+2*h+g)) := by ring
    have k1 : 0 ≤ g-2*h := by linarith
    have k2 : g-2*h ≤ 16*ε^2 := by linarith
    have k3 : (g-2*h)*(2+2*h+g) ≤ 16*ε^2*3 :=
      mul_le_mul k2 (by linarith) (by linarith) (by positivity)
    have k4 : 0 ≤ (g-2*h)*(2+2*h+g) := mul_nonneg k1 (by linarith)
    have k5 : (1-4*h)*((g-2*h)*(2+2*h+g)) ≤ 1*(16*ε^2*3) :=
      mul_le_mul (by linarith) k3 k4 (by norm_num)
    have k6 : 0 ≤ (1-4*h)*((g-2*h)*(2+2*h+g)) := mul_nonneg (by linarith) k4
    have k7 : h^3 ≤ h^2 := by nlinarith [sq_nonneg h]
    have k8 : 0 ≤ h^3 := by positivity
    rw [c,abs_le]
    constructor <;> nlinarith
  have w : (1+g)^2 ≤ 4 := by nlinarith
  have id : r'*x'^2-r*x^2 = x^2*((r'-r*(1-4*h))*(1+g)^2)+r*x^2*((1-4*h)*(1+g)^2-1) := by rw [x1]; ring
  rw [id]
  have rx : 0 ≤ r*x^2 := by positivity
  have y1 : |x^2*((r'-r*(1-4*h))*(1+g)^2)| ≤ x^2*(24*ε^2*r*4) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg (1+g))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul s w (sq_nonneg _) (by positivity)) (sq_nonneg x)
  have y2 : |r*x^2*((1-4*h)*(1+g)^2-1)| ≤ r*x^2*(100*ε^2) := by
    rw [abs_mul,abs_of_nonneg rx]; exact mul_le_mul_of_nonneg_left m rx
  refine (abs_add_le _ _).trans ((add_le_add y1 y2).trans ?_)
  have : 0 ≤ r*x^2*ε^2 := by positivity
  linarith

/-- The first step of a chain. -/
lemma step_zero {r r' x x' ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1/16) (hr : 0 ≤ r)
    (x1 : 1 ≤ x) (hx' : 2*ε ≤ x'-x ∧ x'-x ≤ (2+16*ε)*ε) (s : 0 ≤ r-r' ∧ r-r' ≤ 4*ε*r) :
    |r'*x'^2-r*x^2| ≤ 7*ε*(r*x^2) := by
  have a : x' ≤ x*(1+3*ε) := by nlinarith [mul_le_mul_of_nonneg_right x1 e0.le]
  have b : x ≤ x' := by linarith [hx'.1]
  have a2 : x'^2 ≤ x^2*(1+7*ε) := by
    have := pow_le_pow_left₀ (by linarith) a 2
    have : (1+3*ε)^2 ≤ 1+7*ε := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg x)
    linarith [mul_pow x (1+3*ε) 2]
  have b2 : x^2 ≤ x'^2 := pow_le_pow_left₀ (by linarith) b 2
  have r1 : r' ≤ r := by linarith [s.1]
  have r0 : 0 ≤ r' := by nlinarith [s.2]
  have u1 : r'*x'^2 ≤ r*(x^2*(1+7*ε)) := mul_le_mul r1 a2 (sq_nonneg _) hr
  have u2 : (r*(1-4*ε))*x^2 ≤ r'*x'^2 := mul_le_mul (by linarith [s.2]) b2 (sq_nonneg _) r0
  have : 0 ≤ r*x^2*ε := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Formula (5)** in the form: r_jx_j² is almost constant along a chain of lifts. -/
theorem chain_of {h r : ℕ → ℝ} {ε L : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1/16) (hL : 0 ≤ L)
    (p : ∀ i, 0 < h i) (le : ∀ i, h i ≤ ε)
    (d : ∀ i, 2 ≤ 1/h (i+1)-1/h i ∧ 1/h (i+1)-1/h i ≤ 2+16*ε)
    (c : ∀ i, 0 ≤ h i-h (i+1) ∧ h i-h (i+1) ≤ 2*ε^2)
    (hr : ∀ i, 0 ≤ r i) (s : ∀ i, 0 ≤ r i-r (i+1) ∧ r i-r (i+1) ≤ 4*ε*r i)
    (t : ∀ i, 4*h i*r (i+1)-4*r i*(h i-h (i+1)) ≤ r (i+1)-r (i+2) ∧
      r (i+1)-r (i+2) ≤ 4*h i*r (i+1)) (i : ℕ) (hi : ε*i ≤ L) :
    |r i*(ε/h i)^2-r 0*(ε/h 0)^2| ≤
      (7+200*L)*Real.exp (7+200*L)*ε*(r 0*(ε/h 0)^2) := by
  have dx : ∀ i, 2*ε ≤ ε/h (i+1)-ε/h i ∧ ε/h (i+1)-ε/h i ≤ (2+16*ε)*ε := fun i => by
    have e : ε/h (i+1)-ε/h i = (1/h (i+1)-1/h i)*ε := by ring
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right (d i).1 e0.le,mul_le_mul_of_nonneg_right (d i).2 e0.le⟩
  have u0 : 0 ≤ r 0*(ε/h 0)^2 := mul_nonneg (hr 0) (sq_nonneg _)
  have fin : ∀ y : ℝ, 0 ≤ y → y ≤ (7+200*L)*ε → Real.exp y-1 ≤ (7+200*L)*Real.exp (7+200*L)*ε :=
      fun y y0 y1 => by
    have a := Real.one_sub_le_exp_neg y
    have b : Real.exp y-1 ≤ y*Real.exp y := by
      have := mul_le_mul_of_nonneg_right a (Real.exp_pos y).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at this
      linarith
    have y2 : y ≤ 7+200*L := y1.trans (by nlinarith)
    refine b.trans ((mul_le_mul y1 (Real.exp_le_exp.2 y2) (Real.exp_pos _).le (by positivity)).trans_eq ?_)
    ring
  cases i with
  | zero => rw [sub_self,abs_zero]; positivity
  | succ i =>
    have z := step_zero e0 e1 (hr 0) ((one_le_div (p 0)).2 (le 0)) (dx 0) (s 0)
    have w := grow (u := fun i => r (i+1)*(ε/h (i+1))^2) (κ := 200*ε^2) (by positivity)
      (mul_nonneg (hr _) (sq_nonneg _)) (fun i => step_one e1 (p (i+1)) (le _) (hr _) rfl (dx (i+1)) (by
        have t := t i
        have c := c i
        have s := s i
        have r2 : r i ≤ 2*r (i+1) := by nlinarith [hr i]
        have k1 := mul_le_mul r2 c.2 c.1 (mul_nonneg zero_le_two (hr (i+1)))
        have k2 := mul_le_mul_of_nonneg_left c.2 (hr (i+1))
        have k3 := mul_nonneg (hr (i+1)) c.1
        have k4 := mul_nonneg (hr (i+1)) (sq_nonneg ε)
        rw [abs_le]
        constructor <;> linarith [t.1,t.2])) i
    change |r (i+1)*(ε/h (i+1))^2-r (0+1)*(ε/h (0+1))^2| ≤
      (Real.exp (200*ε^2*i)-1)*(r (0+1)*(ε/h (0+1))^2) at w
    rw [Nat.zero_add] at w
    change |r 1*(ε/h 1)^2-r 0*(ε/h 0)^2| ≤ _ at z
    have il : ε*i ≤ L := by push_cast at hi; linarith
    have E := fin (7*ε+200*ε^2*i) (by positivity) (by
      have := mul_le_mul_of_nonneg_left il e0.le
      linarith)
    rw [Real.exp_add] at E
    have e7 := Real.add_one_le_exp (7*ε)
    have g0 : 1 ≤ Real.exp (200*ε^2*i) := Real.one_le_exp (by positivity)
    generalize Real.exp (200*ε^2*i) = G at *
    generalize r (i+1)*(ε/h (i+1))^2 = A at *
    generalize r 1*(ε/h 1)^2 = B at *
    generalize r 0*(ε/h 0)^2 = D at *
    have b1 : B ≤ (1+7*ε)*D := by linarith [(abs_le.1 z).2]
    have q1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ G-1 by linarith)
    have q2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e7 (show 0 ≤ G by linarith)) u0
    have q3 := mul_le_mul_of_nonneg_right E u0
    calc |A-D| = |(A-B)+(B-D)| := by rw [sub_add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add w z)
      _ ≤ _ := by linarith

/-- For x, y ≥ 1, |1/x² − 1/y²| ≤ 2|x − y|. -/
lemma inv_sq {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |1/x^2-1/y^2| ≤ 2*|x-y| := by
  have a : 1/x^2-1/y^2 = (y-x)*((x+y)/(x^2*y^2)) := by
    have : x ≠ 0 := by linarith
    have : y ≠ 0 := by linarith
    field_simp; ring
  have b : (x+y)/(x^2*y^2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have p : 1 ≤ x*y := by nlinarith
    have q : x+y ≤ 1+x*y := by nlinarith
    nlinarith
  rw [a,abs_mul,abs_of_nonneg (show 0 ≤ (x+y)/(x^2*y^2) by positivity),abs_sub_comm,mul_comm]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

#print axioms chain_of
end Kol.Rg
