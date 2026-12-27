import LcThree
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-! local-comparison, §9.4: Proposition 11, the rate of cancellation at one cut over {1,3}. -/
namespace Kol.Lc.Three
open List Filter Topology Real

/-- The alternating sum of the letters of a word, and their sum. -/
def alts : List Bool → ℤ
  | [] => 0
  | c::w => v3 c-alts w
def tot : List Bool → ℤ
  | [] => 0
  | c::w => v3 c+tot w

lemma length_E3 (w : List Bool) : ∀ b, ((E3 b w).length : ℤ) = tot w := by
  induction w with
  | nil => intro b; rfl
  | cons c w ih =>
    intro b
    change ((replicate (v3 c) b++E3 (!b) w).length : ℤ) = v3 c+tot w
    rw [length_append,length_replicate,Nat.cast_add,ih]

lemma tot_append (u w : List Bool) : tot (u++w) = tot u+tot w := by
  induction u with
  | nil => simp [tot]
  | cons c u ih => simp only [cons_append,tot,ih]; ring

lemma tot_E3 (w : List Bool) : ∀ b, tot (E3 b w) = 2*tot w+(if b then alts w else -alts w) := by
  induction w with
  | nil => intro b; cases b <;> rfl
  | cons c w ih =>
    intro b
    have e : tot (replicate (v3 c) b) = v3 c*v3 b := by cases b <;> cases c <;> rfl
    change tot (replicate (v3 c) b++E3 (!b) w) = _
    rw [tot_append,e,ih]
    cases b <;> cases c <;> simp [tot,alts,v3] <;> ring

lemma Ex3_last (n : ℕ) : ∀ w x, Ex3 (n+1) w x = E3 (x n) (Ex3 n w x) := by
  induction n with
  | zero => intro w x; rfl
  | succ n ih => intro w x; exact ih (E3 (x 0) w) fun i => x (i+1)

lemma L3_tot (n : ℕ) (y : ℕ → Bool) : (L3 (n+1) y : ℤ) = tot (Ex3 n [true] y) := by
  unfold L3 ell3; rw [Ex3_last]; exact length_E3 _ _

lemma L3_two (n : ℕ) (y : ℕ → Bool) : (L3 (n+2) y : ℤ) = 2*L3 (n+1) y+
    (if y n then alts (Ex3 n [true] y) else -alts (Ex3 n [true] y)) := by
  rw [L3_tot (n+1),Ex3_last,tot_E3,← L3_tot]

/-- d(w) for the word w of the first m letters of y. -/
noncomputable def d3 (m : ℕ) (y : ℕ → Bool) : ℝ :=
  (alts (Ex3 m [true] y) : ℝ)/tot (Ex3 m [true] y)

lemma L3_pos (n : ℕ) (y : ℕ → Bool) : 1 ≤ L3 n y := by
  have a := main n y
  have : ∀ n y, 1 ≤ S3 n y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [S3_succ]
      cases y 0
      · exact ih _
      · exact (ih _).trans (main n (tl3 y)).1
  exact (this n y).trans a.1

lemma d3_false {m : ℕ} {y : ℕ → Bool} (h : y m = false) :
    (L3 (m+2) y : ℝ) = (2-d3 m y)*L3 (m+1) y := by
  have a := L3_two m y
  have p : (0 : ℝ) < L3 (m+1) y := by exact_mod_cast L3_pos _ _
  have e : (tot (Ex3 m [true] y) : ℝ) = L3 (m+1) y := by exact_mod_cast (L3_tot m y).symm
  rw [h] at a
  have a' : (L3 (m+2) y : ℝ) = 2*L3 (m+1) y+-(alts (Ex3 m [true] y) : ℝ) := by
    have : (L3 (m+2) y : ℤ) = 2*L3 (m+1) y+-(alts (Ex3 m [true] y)) := a
    exact_mod_cast this
  rw [a',d3,e]; field_simp; ring

lemma d3_true {m : ℕ} {y : ℕ → Bool} (h : y m = true) :
    (L3 (m+2) y : ℝ) = (2+d3 m y)*L3 (m+1) y := by
  have a := L3_two m y
  have p : (0 : ℝ) < L3 (m+1) y := by exact_mod_cast L3_pos _ _
  have e : (tot (Ex3 m [true] y) : ℝ) = L3 (m+1) y := by exact_mod_cast (L3_tot m y).symm
  rw [h] at a
  have a' : (L3 (m+2) y : ℝ) = 2*L3 (m+1) y+(alts (Ex3 m [true] y) : ℝ) := by
    have : (L3 (m+2) y : ℤ) = 2*L3 (m+1) y+(alts (Ex3 m [true] y)) := a
    exact_mod_cast this
  rw [a',d3,e]; field_simp

/-- The six bounds on the minors of (x,y,X,Y) and (x₁,y₁,X₁,Y₁). -/
structure Six (t x y X Y x1 y1 X1 Y1 : ℝ) : Prop where
  a : |x*y1-y*x1| ≤ t*(5*(y-x))
  b : |x*X1-X*x1| ≤ t*(5*(x+X))
  c : |x*Y1-Y*x1| ≤ t*(7*x+3*X+3*Y)
  d : |y*X1-X*y1| ≤ t*(7*X+3*x+3*y)
  e : |y*Y1-Y*y1| ≤ t*(8*(y+Y)-x-X)
  f : |X*Y1-Y*X1| ≤ t*(5*(Y-X))

lemma Six.swap {t x y X Y x1 y1 X1 Y1 : ℝ} (h : Six t x y X Y x1 y1 X1 Y1) :
    Six t X Y x y X1 Y1 x1 y1 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨f,?_,?_,?_,?_,a⟩
  · rw [abs_sub_comm] at b; convert b using 2; ring
  · rw [abs_sub_comm] at d; convert d using 2
  · rw [abs_sub_comm] at c; convert c using 2
  · rw [abs_sub_comm] at e; convert e using 2 ; ring

/-- A new letter 1 in front. -/
lemma Six.step {t x y X Y x1 y1 X1 Y1 : ℝ} (h : Six t x y X Y x1 y1 X1 Y1) (t0 : 0 ≤ t)
    (x0 : 0 ≤ x) (X0 : 0 ≤ X) (h1 : x ≤ y) (h2 : X ≤ Y) (h3 : y ≤ 3*(x+Y)) (h4 : Y ≤ 3*(X+y))
    (h5 : y ≤ 5*x+3*X) (h6 : Y ≤ 5*X+3*x) :
    Six (63/40*t) x (2*x+X) Y (2*Y+y) x1 (2*x1+X1) Y1 (2*Y1+y1) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have m0 := mul_nonneg t0 x0
  have m0' := mul_nonneg t0 X0
  have m1 := mul_le_mul_of_nonneg_left h1 t0
  have m2 := mul_le_mul_of_nonneg_left h2 t0
  have m3 := mul_le_mul_of_nonneg_left h3 t0
  have m4 := mul_le_mul_of_nonneg_left h4 t0
  have m5 := mul_le_mul_of_nonneg_left h5 t0
  have m6 := mul_le_mul_of_nonneg_left h6 t0
  rw [abs_le] at a b c d e f
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  obtain ⟨c,c'⟩ := c
  obtain ⟨d,d'⟩ := d
  obtain ⟨e,e'⟩ := e
  obtain ⟨f,f'⟩ := f
  ring_nf at a a' b b' c c' d d' e e' f f' m0 m0' m1 m2 m3 m4 m5 m6
  constructor <;> rw [abs_le] <;> constructor <;> ring_nf <;> linarith

lemma minors (m : ℕ) : ∀ y : ℕ → Bool, y m = false →
    Six (2/5*(63/40)^m) (S3 (m+1) y) (L3 (m+1) y) (S3 (m+1) (C3 y)) (L3 (m+1) (C3 y))
      (S3 (m+2) y) (L3 (m+2) y) (S3 (m+2) (C3 y)) (L3 (m+2) (C3 y)) := by
  induction m with
  | zero =>
    intro y h
    have h' : C3 y 0 = true := by simp [C3,h]
    have s1 (z) : S3 1 z = 1 := by rw [S3_succ]; cases z 0 <;> rfl
    have l1 (z) : L3 1 z = 3 := by rw [L3_succ]; cases z 0 <;> rfl
    have e1 : S3 2 y = 1 := by rw [S3_succ,h]; exact s1 _
    have e2 : L3 2 y = 3 := by
      rw [L3_succ,h]; change 2*S3 1 _+S3 1 _ = 3; rw [s1,s1]
    have e3 : S3 2 (C3 y) = 3 := by rw [S3_succ,h']; exact l1 _
    have e4 : L3 2 (C3 y) = 9 := by
      rw [L3_succ,h']; change 2*L3 1 _+L3 1 _ = 9; rw [l1,l1]
    rw [zero_add,zero_add,s1,l1,s1,l1,e1,e2,e3,e4]
    constructor <;> norm_num
  | succ m ih =>
    intro y h
    have g := ih (tl3 y) h
    set u := tl3 y with hu
    have g1 := main (m+1) u
    have g2 := main (m+1) (C3 u)
    rw [C3_C3] at g2
    have r1 : (S3 (m+1) u : ℝ) ≤ L3 (m+1) u := by exact_mod_cast g1.1
    have r2 : (S3 (m+1) (C3 u) : ℝ) ≤ L3 (m+1) (C3 u) := by exact_mod_cast g2.1
    have r3 : (L3 (m+1) u : ℝ) ≤ 3*(S3 (m+1) u+L3 (m+1) (C3 u)) := by exact_mod_cast g1.2.1
    have r4 : (L3 (m+1) (C3 u) : ℝ) ≤ 3*(S3 (m+1) (C3 u)+L3 (m+1) u) := by exact_mod_cast g2.2.1
    have r5 : (L3 (m+1) u : ℝ) ≤ 5*S3 (m+1) u+3*S3 (m+1) (C3 u) := by exact_mod_cast g1.2.2
    have r6 : (L3 (m+1) (C3 u) : ℝ) ≤ 5*S3 (m+1) (C3 u)+3*S3 (m+1) u := by exact_mod_cast g2.2.2
    have t0 : (0 : ℝ) ≤ 2/5*(63/40)^m := by positivity
    have et : (2/5*(63/40)^(m+1) : ℝ) = 63/40*(2/5*(63/40)^m) := by rw [pow_succ]; ring
    have k1 (n : ℕ) (z : ℕ → Bool) (q : z 0 = false) : (S3 (n+1) z : ℝ) = S3 n (tl3 z) ∧
        (L3 (n+1) z : ℝ) = 2*S3 n (tl3 z)+S3 n (C3 (tl3 z)) := by
      rw [S3_succ,L3_succ,q]; exact ⟨rfl,by push_cast; rfl⟩
    have k2 (n : ℕ) (z : ℕ → Bool) (q : z 0 = true) : (S3 (n+1) z : ℝ) = L3 n (tl3 z) ∧
        (L3 (n+1) z : ℝ) = 2*L3 n (tl3 z)+L3 n (C3 (tl3 z)) := by
      rw [S3_succ,L3_succ,q]; exact ⟨rfl,by push_cast; rfl⟩
    rw [et]
    cases q : y 0
    · have q' : C3 y 0 = true := by simp [C3,q]
      rw [(k1 (m+1) y q).1,(k1 (m+1) y q).2,(k1 (m+2) y q).1,(k1 (m+2) y q).2,
        (k2 (m+1) _ q').1,(k2 (m+1) _ q').2,(k2 (m+2) _ q').1,(k2 (m+2) _ q').2,tl_C,C3_C3,← hu]
      exact g.step t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) r1 r2 r3 r4 r5 r6
    · have q' : C3 y 0 = false := by simp [C3,q]
      rw [(k2 (m+1) y q).1,(k2 (m+1) y q).2,(k2 (m+2) y q).1,(k2 (m+2) y q).2,
        (k1 (m+1) _ q').1,(k1 (m+1) _ q').2,(k1 (m+2) _ q').1,(k1 (m+2) _ q').2,tl_C,C3_C3,← hu]
      exact (g.swap.step t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) r2 r1 r4 r3 r6 r5).swap

lemma growth (n : ℕ) : ∀ y, 2*goldenRatio^2*goldenRatio^n ≤
    S3 n y+goldenRatio*L3 n y+goldenRatio^2*S3 n (C3 y) := by
  have g := goldenRatio_sq
  have g0 := goldenRatio_pos
  induction n with
  | zero =>
    intro y
    change _ ≤ ((1 : ℕ) : ℝ)+goldenRatio*(1 : ℕ)+goldenRatio^2*(1 : ℕ)
    rw [g,pow_zero,Nat.cast_one]; linarith
  | succ n ih =>
    intro y
    set u := tl3 y with hu
    have r1 : (S3 n u : ℝ) ≤ L3 n u := by exact_mod_cast (main n u).1
    have r2 : (S3 n (C3 u) : ℝ) ≤ L3 n (C3 u) := by exact_mod_cast (main n (C3 u)).1
    have g3 : goldenRatio^3 = 2*goldenRatio+1 := by
      rw [pow_succ,g,add_mul,← pow_two,g]; ring
    rw [pow_succ goldenRatio n]
    cases q : y 0
    · have q' : C3 y 0 = true := by simp [C3,q]
      have i := mul_le_mul_of_nonneg_right (ih (C3 u)) g0.le
      rw [C3_C3] at i
      rw [S3_succ,L3_succ,S3_succ,q,q',tl_C,← hu]
      change _ ≤ (S3 n u : ℝ)+goldenRatio*((2*S3 n u+S3 n (C3 u) : ℕ) : ℝ)+
        goldenRatio^2*L3 n (C3 u)
      push_cast
      have e : (S3 n (C3 u)+goldenRatio*L3 n (C3 u)+goldenRatio^2*S3 n u)*goldenRatio =
        goldenRatio*S3 n (C3 u)+goldenRatio^2*L3 n (C3 u)+goldenRatio^3*S3 n u := by ring
      rw [e,g3] at i
      refine (le_of_eq (by ring)).trans (i.trans ?_)
      linarith
    · have q' : C3 y 0 = false := by simp [C3,q]
      have i := mul_le_mul_of_nonneg_right (ih u) g0.le
      rw [S3_succ,L3_succ,S3_succ,q,q',tl_C,← hu]
      change _ ≤ (L3 n u : ℝ)+goldenRatio*((2*L3 n u+L3 n (C3 u) : ℕ) : ℝ)+
        goldenRatio^2*S3 n (C3 u)
      push_cast
      have e : (S3 n u+goldenRatio*L3 n u+goldenRatio^2*S3 n (C3 u))*goldenRatio =
        goldenRatio*S3 n u+goldenRatio^2*L3 n u+goldenRatio^3*S3 n (C3 u) := by ring
      rw [e,g3] at i
      refine (le_of_eq (by ring)).trans (i.trans ?_)
      rw [g]
      have i1 := mul_le_mul_of_nonneg_left r1 g0.le
      have i2 := mul_le_mul_of_nonneg_left r2 g0.le
      linarith

lemma sum_growth (n : ℕ) (y : ℕ → Bool) : 2*goldenRatio^n ≤ L3 n y+L3 n (C3 y) := by
  have h := growth n y
  have g := goldenRatio_sq
  have g0 := goldenRatio_pos
  have r1 : (S3 n y : ℝ) ≤ L3 n y := by exact_mod_cast (main n y).1
  have r2 : (S3 n (C3 y) : ℝ) ≤ L3 n (C3 y) := by exact_mod_cast (main n (C3 y)).1
  have i2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ goldenRatio^2 by positivity)
  have : goldenRatio^2*(2*goldenRatio^n) ≤ goldenRatio^2*(L3 n y+L3 n (C3 y)) := by
    calc _ = 2*goldenRatio^2*goldenRatio^n := by ring
      _ ≤ _ := h
      _ ≤ (1+goldenRatio)*L3 n y+goldenRatio^2*L3 n (C3 y) := by linarith
      _ = _ := by rw [g]; ring
  exact le_of_mul_le_mul_left this (by positivity)

lemma golden_low : (1.618 : ℝ) < goldenRatio := by
  nlinarith [goldenRatio_sq,goldenRatio_pos]

lemma close {m : ℕ} {a c p q D E : ℝ}
    (b : |a*((2+E)*c)-c*((2-D)*a)| ≤ 2/5*(63/40)^m*(8*(a+c)-p-q))
    (s : 2*goldenRatio^(m+1) ≤ a+c) (t1 : a ≤ 18*c) (t2 : c ≤ 18*a) (p1 : 0 < a) (p2 : 0 < c)
    (q1 : 0 ≤ p) (q2 : 0 ≤ q) : |D+E| ≤ 20*0.9735^m := by
  have g0 := goldenRatio_pos
  have e : a*((2+E)*c)-c*((2-D)*a) = (D+E)*(a*c) := by ring
  rw [e,abs_mul,abs_of_pos (mul_pos p1 p2)] at b
  have τ0 : (0 : ℝ) < (63/40)^m := by positivity
  have b' : |D+E| *(a*c) ≤ 16/5*(63/40)^m*(a+c) := by
    have := mul_nonneg τ0.le (add_nonneg q1 q2)
    linarith
  have k : (a+c)*(a+c) ≤ 361/18*(a*c) := by
    linarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2)]
  -- multiply b' by a+c and use k
  have j : |D+E| *(a+c) ≤ 16/5*(63/40)^m*(361/18) := by
    have i1 := mul_le_mul_of_nonneg_left b' (show 0 ≤ a+c by positivity)
    have i2 := mul_le_mul_of_nonneg_left k (show 0 ≤ 16/5*(63/40 : ℝ)^m by positivity)
    refine le_of_mul_le_mul_right ?_ (mul_pos p1 p2)
    calc _ = (a+c)*(|D+E| *(a*c)) := by ring
      _ ≤ _ := i1
      _ = 16/5*(63/40)^m*((a+c)*(a+c)) := by ring
      _ ≤ _ := i2
      _ = _ := by ring
  have i := mul_le_mul_of_nonneg_left s (abs_nonneg (D+E))
  have gm : (63/40 : ℝ)^m ≤ 0.9735^m*goldenRatio^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [golden_low]) _
  have f : (0 : ℝ) < goldenRatio^(m+1) := by positivity
  refine le_of_mul_le_mul_right ?_ f
  have w : 16/5*(361/18)/2 ≤ 20*goldenRatio := by linarith [golden_low]
  have w' := mul_le_mul_of_nonneg_left w (show 0 ≤ 0.9735^m*goldenRatio^m by positivity)
  calc _ ≤ 16/5*(361/18)/2*(63/40)^m := by linarith
    _ ≤ 16/5*(361/18)/2*(0.9735^m*goldenRatio^m) :=
      mul_le_mul_of_nonneg_left gm (by norm_num)
    _ = 0.9735^m*goldenRatio^m*(16/5*(361/18)/2) := mul_comm _ _
    _ ≤ 0.9735^m*goldenRatio^m*(20*goldenRatio) := w'
    _ = _ := by rw [pow_succ]; ring

lemma eleven_aux {m : ℕ} {y : ℕ → Bool} (h : y m = false) :
    |d3 m y+d3 m (C3 y)| ≤ 20*0.9735^m := by
  have h' : C3 y m = true := by simp [C3,h]
  have e1 := d3_false h
  have e2 := d3_true h'
  have b := (minors m y h).e
  have s := sum_growth (m+1) y
  have t1 : (L3 (m+1) y : ℝ) ≤ 18*L3 (m+1) (C3 y) := by exact_mod_cast three_three (m+1) y
  have t2 : (L3 (m+1) (C3 y) : ℝ) ≤ 18*L3 (m+1) y := by
    have := three_three (m+1) (C3 y); rw [C3_C3] at this; exact_mod_cast this
  have p1 : (0 : ℝ) < L3 (m+1) y := by exact_mod_cast L3_pos _ _
  have p2 : (0 : ℝ) < L3 (m+1) (C3 y) := by exact_mod_cast L3_pos _ _
  rw [e1,e2] at b
  have q1 : (0 : ℝ) ≤ S3 (m+1) y := Nat.cast_nonneg _
  have q2 : (0 : ℝ) ≤ S3 (m+1) (C3 y) := Nat.cast_nonneg _
  exact close b s t1 t2 p1 p2 q1 q2

/-- **Proposition 11**, the rate. y runs over all rays, and d(w) depends on the first m letters. -/
theorem proposition_eleven (m : ℕ) (y : ℕ → Bool) : |d3 m y+d3 m (C3 y)| ≤ 20*0.9735^m := by
  cases h : y m
  · exact eleven_aux h
  · have := eleven_aux (m := m) (y := C3 y) (by simp [C3,h])
    rwa [C3_C3,add_comm] at this

lemma small {p q : ℕ → ℝ} (h1 : ∀ m, |p m| ≤ 8) (h2 : ∀ m : ℕ, (m : ℝ)+2 ≤ q m) :
    Tendsto (fun m => p m/q m) atTop (𝓝 0) := by
  have l : Tendsto (fun m : ℕ => 8/((m : ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have b (m : ℕ) : |p m/q m| ≤ 8/((m : ℝ)+2) := by
    have p0 : 0 < q m := lt_of_lt_of_le (by positivity) (h2 m)
    rw [abs_div,abs_of_pos p0]
    exact div_le_div₀ (by norm_num) (h1 m) (by positivity) (h2 m)
  have l' : Tendsto (fun m : ℕ => -(8/((m : ℝ)+2))) atTop (𝓝 0) := by simpa using l.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l' l (fun m => (abs_le.1 (b m)).1)
    fun m => (abs_le.1 (b m)).2

/-- **Proposition 11**, the limit for the letters 3. -/
theorem eleven_limit {ω : ℝ} (h : ω^3 = 2*ω^2+1) : 2.2055 < ω ∧ ω < 2.2056 ∧
    Tendsto (fun m => d3 m th3) atTop (𝓝 (ω-2)) := by
  have w2 : 2 < ω := by nlinarith [sq_nonneg ω]
  have a1 : 2.2055 < ω := by
    by_contra! q
    nlinarith [mul_nonneg (sub_nonneg.2 q) (sq_nonneg ω),mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 w2.le)]
  have a2 : ω < 2.2056 := by
    by_contra! q
    nlinarith [mul_nonneg (sub_nonneg.2 q) (sq_nonneg ω),mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 q)]
  refine ⟨a1,a2,?_⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ → ℝ, v = fun n => (L3 n th3 : ℝ) := ⟨_,rfl⟩
  have r (n : ℕ) : v (n+3) = 2*v (n+2)+v n+2 := by
    simp only [hv]; exact_mod_cast th_rec n
  have v0 : v 0 = 1 := by simp only [hv]; exact_mod_cast (rfl : L3 0 th3 = 1)
  have v1 : v 1 = 3 := by simp only [hv]; exact_mod_cast (rfl : L3 1 th3 = 3)
  have v2 : v 2 = 9 := by simp only [hv]; exact_mod_cast (rfl : L3 2 th3 = 9)
  have big (n : ℕ) : (n : ℝ)+1 ≤ v n ∧ (n : ℝ)+2 ≤ v (n+1) ∧ (n : ℝ)+3 ≤ v (n+2) := by
    induction n with
    | zero => rw [v0,v1,v2]; norm_num
    | succ n ih =>
      obtain ⟨i,j,k⟩ := ih
      have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := r n
      push_cast
      exact ⟨by linarith,by linarith,by rw [show n+1+2 = n+3 by ring]; linarith⟩
  have ip : 0 < ω⁻¹ := by positivity
  have iv : ω⁻¹*ω = 1 := inv_mul_cancel₀ (by positivity)
  have i2 : ω⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) w2.le
  have cf : ω⁻¹ = ω*(ω-2) := by
    have : ω⁻¹*(ω^3-2*ω^2) = ω⁻¹*1 := by rw [h]; ring
    have e : ω⁻¹*(ω^3-2*ω^2) = (ω⁻¹*ω)*(ω*(ω-2)) := by ring
    rw [e,iv] at this; linarith
  have rec' (n : ℕ) : v (n+3)-ω*v (n+2) =
      -(ω-2)*(v (n+2)-ω*v (n+1))-ω⁻¹*(v (n+1)-ω*v n)+2 := by
    have : ω⁻¹*(v (n+1)-ω*v n) = ω⁻¹*v (n+1)-(ω⁻¹*ω)*v n := by ring
    rw [this,iv,cf,r]; ring
  have bd (n : ℕ) : |v (n+1)-ω*v n| ≤ 8 ∧ |v (n+2)-ω*v (n+1)| ≤ 8 := by
    induction n with
    | zero =>
      rw [zero_add,zero_add,v0,v1,v2]
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show n+1+2 = n+3 by ring,show n+1+1 = n+2 by ring,rec']
      obtain ⟨p,q⟩ := ih
      rw [abs_le] at p q ⊢
      have m1 := mul_le_mul_of_nonneg_left q.1 (show 0 ≤ ω-2 by linarith)
      have m2 := mul_le_mul_of_nonneg_left q.2 (show 0 ≤ ω-2 by linarith)
      have m3 := mul_le_mul_of_nonneg_left p.1 ip.le
      have m4 := mul_le_mul_of_nonneg_left p.2 ip.le
      constructor <;> linarith
  have e (m : ℕ) : d3 m th3 = (ω-2)+(v (m+2)-ω*v (m+1))/v (m+1) := by
    have p : 0 < v (m+1) := lt_of_lt_of_le (by positivity) (big m).2.1
    have := d3_true (m := m) (y := th3) rfl
    have : v (m+2) = (2+d3 m th3)*v (m+1) := by rw [hv]; exact this
    rw [this,show (2+d3 m th3)*v (m+1)-ω*v (m+1) = (2+d3 m th3-ω)*v (m+1) by ring,
      mul_div_cancel_right₀ _ p.ne']; ring
  clear hv
  rw [show (fun m => d3 m th3) = fun m => (ω-2)+(v (m+2)-ω*v (m+1))/v (m+1) from funext e]
  have z : Tendsto (fun m => (v (m+2)-ω*v (m+1))/v (m+1)) atTop (𝓝 0) :=
    small (fun m => (bd m).2) fun m => (big m).2.1
  simpa using z.const_add (ω-2)

end Kol.Lc.Three
#print axioms Kol.Lc.Three.proposition_eleven
#print axioms Kol.Lc.Three.eleven_limit
