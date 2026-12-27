import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Bitwise
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! local-comparison, §5: Theorem 6, the alphabet {1,3}. Letters are Booleans, true = 3. -/
namespace Kol.Lc.Three
open List

/-- The letter as a number. -/
def v3 (c : Bool) : ℕ := if c then 3 else 1
/-- One expansion step with first letter b. -/
def E3 : Bool → List Bool → List Bool
  | _,[] => []
  | b,c::w => replicate (v3 c) b++E3 (!b) w
/-- n expansion steps with first letters x. -/
def Ex3 : ℕ → List Bool → (ℕ → Bool) → List Bool
  | 0,w,_ => w
  | n+1,w,x => Ex3 n (E3 (x 0) w) fun i => x (i+1)
def ell3 (n : ℕ) (w : List Bool) (x : ℕ → Bool) : ℕ := (Ex3 n w x).length
/-- The exchange of 1 and 3. -/
def C3 (x : ℕ → Bool) : ℕ → Bool := fun i => !x i
/-- L_n(y): the letter 3. -/
def L3 (n : ℕ) (y : ℕ → Bool) : ℕ := ell3 n [true] y
/-- S_n(y): the letter 1. -/
def S3 (n : ℕ) (y : ℕ → Bool) : ℕ := ell3 n [false] y

/-- The ray after m letters: every crossing is the exchange. -/
def cr3 (m : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i => m.bodd ^^ x i

variable {n m : ℕ} {x y z : ℕ → Bool} {u w : List Bool} {b c : Bool}

@[simp] lemma C3_C3 (x : ℕ → Bool) : C3 (C3 x) = x := by funext i; simp [C3]
lemma cr3_one (x : ℕ → Bool) : cr3 1 x = C3 x := by funext i; simp [cr3,C3]

lemma E3_append (u w : List Bool) : ∀ b, E3 b (u++w) = E3 b u++E3 (u.length.bodd ^^ b) w := by
  induction u with
  | nil => intro b; simp [E3]
  | cons c u ih =>
    intro b
    rw [cons_append,E3,E3,ih,length_cons,Nat.bodd_succ,append_assoc]
    congr 3; cases u.length.bodd <;> cases b <;> rfl

lemma bodd_E3 (u : List Bool) : ∀ b, (E3 b u).length.bodd = u.length.bodd := by
  induction u with
  | nil => intro b; rfl
  | cons c u ih =>
    intro b
    rw [E3,length_append,length_replicate,Nat.bodd_add,ih,length_cons,Nat.bodd_succ]
    cases c <;> simp [v3]

/-- The crossing maps over {1,3} are the exchange of letters: behind a word of m letters the ray is
x for even m and Cx for odd m. -/
theorem ell3_append (n : ℕ) : ∀ u w x, ell3 n (u++w) x = ell3 n u x+ell3 n w (cr3 u.length x) := by
  induction n with
  | zero => intro u w x; exact length_append
  | succ n ih =>
    intro u w x
    change ell3 n (E3 (x 0) (u++w)) _ = ell3 n (E3 (x 0) u) _+ell3 n (E3 (u.length.bodd ^^ x 0) w) _
    rw [E3_append,ih]
    congr 2
    funext i; change ((E3 (x 0) u).length.bodd ^^ _) = _; rw [bodd_E3]; rfl

lemma ell3_cons (n : ℕ) (c : Bool) (w : List Bool) (x : ℕ → Bool) :
    ell3 n (c::w) x = ell3 n [c] x+ell3 n w (C3 x) := by
  have := ell3_append n [c] w x
  rwa [show cr3 [c].length x = C3 x from cr3_one x] at this

/-- The mass of the letter c with ray y. -/
def ms (n : ℕ) (c : Bool) (y : ℕ → Bool) : ℕ := ell3 n [c] y

/-- The ray without its first letter. -/
def tl3 (y : ℕ → Bool) : ℕ → Bool := fun i => y (i+1)

lemma S3_succ (n : ℕ) (y : ℕ → Bool) : S3 (n+1) y = ms n (y 0) (tl3 y) := rfl
lemma L3_succ (n : ℕ) (y : ℕ → Bool) :
    L3 (n+1) y = 2*ms n (y 0) (tl3 y)+ms n (y 0) (C3 (tl3 y)) := by
  change ell3 n [y 0,y 0,y 0] (tl3 y) = _
  rw [ell3_cons n (y 0) [y 0,y 0],ell3_cons n (y 0) [y 0],C3_C3]; unfold ms; ring

lemma tl_C (y : ℕ → Bool) : tl3 (C3 y) = C3 (tl3 y) := rfl

/-- S ≤ L, the claim (5.1), and the bound behind "one 1 against one 3". -/
lemma main (n : ℕ) : ∀ y, S3 n y ≤ L3 n y ∧ L3 n y ≤ 3*(S3 n y+L3 n (C3 y)) ∧
    L3 n y ≤ 5*S3 n y+3*S3 n (C3 y) := by
  induction n with
  | zero => intro y; exact ⟨le_rfl,by change 1 ≤ 3*(1+1); norm_num,by change 1 ≤ 5*1+3*1; norm_num⟩
  | succ n ih =>
    intro y
    have a := ih (tl3 y)
    have b := ih (C3 (tl3 y))
    rw [C3_C3] at b
    rw [S3_succ,L3_succ,L3_succ,S3_succ,tl_C,C3_C3,show C3 y 0 = !y 0 from rfl]
    unfold L3 S3 at a b
    cases y 0 <;> simp only [Bool.not_true,Bool.not_false] <;> unfold ms <;> omega

/-- **Theorem 6**, the first bound. -/
theorem one_three (n : ℕ) (z : ℕ → Bool) : S3 n z ≤ 5*L3 n (C3 z) := by
  cases n with
  | zero => change 1 ≤ 5*1; norm_num
  | succ n =>
    have a := main n (tl3 z)
    have b := main n (C3 (tl3 z))
    rw [C3_C3] at b
    rw [S3_succ,L3_succ,tl_C,C3_C3,show C3 z 0 = !z 0 from rfl]
    unfold L3 S3 at a b
    cases z 0 <;> simp only [Bool.not_true,Bool.not_false] <;> unfold ms <;> omega

/-- **Theorem 6**, the second bound. -/
theorem three_three (n : ℕ) (z : ℕ → Bool) : L3 n z ≤ 18*L3 n (C3 z) := by
  have a := (main n z).2.1
  have b := one_three n z
  omega

/-! ### Rows -/

/-- All runs of the row r have 1 or 3 letters. -/
def Runs (r : ℤ → Bool) : Prop := ∀ z, r z ≠ r (z+1) →
  r (z+1) ≠ r (z+2) ∨ (r (z+1) = r (z+2) ∧ r (z+2) = r (z+3) ∧ r (z+3) ≠ r (z+4))
/-- Every letter is in a finite run: there are run ends in both directions. -/
def Ends (r : ℤ → Bool) : Prop := ∀ z, ∃ y < z, r y ≠ r (y+1)

/-- The ray at the cut before the letter s, when it is y at the cut before the letter 0. -/
def at3 (y : ℕ → Bool) (s : ℤ) : ℕ → Bool := fun i => s.bodd ^^ y i

/-- The word of m letters from s on. -/
def wo3 (r : ℤ → Bool) : ℤ → ℕ → List Bool
  | _,0 => []
  | s,m+1 => r s::wo3 r (s+1) m

lemma at3_succ (y : ℕ → Bool) (s : ℤ) : at3 y (s+1) = C3 (at3 y s) := by
  funext i; simp [at3,C3,Int.bodd_add]

/-- The mass of a block is the sum of the masses of its letters. -/
lemma mass_block (r : ℤ → Bool) (y : ℕ → Bool) (n m : ℕ) : ∀ s : ℤ,
    ell3 n (wo3 r s m) (at3 y s) = ∑ j ∈ Finset.range m, ms n (r (s+j)) (at3 y (s+j)) := by
  induction m with
  | zero =>
    intro s
    have := ell3_append n [] [] (at3 y s)
    change ell3 n [] _ = 0
    rw [show cr3 ([] : List Bool).length (at3 y s) = at3 y s by funext i; simp [cr3]] at this
    simp only [append_nil] at this; omega
  | succ m ih =>
    intro s
    rw [wo3,ell3_cons,← at3_succ,ih,Finset.sum_range_succ']
    simp only [Nat.cast_zero,add_zero]
    rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [show s+1+(j : ℤ) = s+(j+1) by ring]

/-- **Theorem 6**, rows: a letter weighs at most three times any six consecutive letters. -/
theorem six_letters {r : ℤ → Bool} (h : Runs r) (e : Ends r) (y : ℕ → Bool) (n : ℕ) (s a : ℤ) :
    ms n (r s) (at3 y s) ≤ 3*ell3 n (wo3 r a 6) (at3 y a) := by
  -- a run end among the first three letters
  have ends (a : ℤ) : r a ≠ r (a+1) ∨ r (a+1) ≠ r (a+2) ∨ r (a+2) ≠ r (a+3) := by
    by_contra! q
    obtain ⟨q1,q2,q3⟩ := q
    -- the last run end before a
    obtain ⟨z,z1,z2⟩ := Int.exists_greatest_of_bdd (P := fun z => z < a ∧ r z ≠ r (z+1))
      ⟨a,fun z hz => hz.1.le⟩ (e a)
    have next (w : ℤ) (h1 : z < w) (h2 : w < a+3) : r w = r (w+1) := by
      by_cases q : w < a
      · by_contra q'; have := z2 w ⟨q,q'⟩; omega
      · rcases (show w = a ∨ w = a+1 ∨ w = a+2 by omega) with rfl | rfl | rfl
        · exact q1
        · rw [show a+1+1 = a+2 by ring]; exact q2
        · rw [show a+2+1 = a+3 by ring]; exact q3
    have z0 := z1.1
    have n1 := next (z+1) (by omega) (by omega)
    have n3 := next (z+3) (by omega) (by omega)
    rw [show z+1+1 = z+2 by ring] at n1
    rw [show z+3+1 = z+4 by ring] at n3
    rcases h z z1.2 with g | ⟨-,-,g⟩
    · exact g n1
    · exact g n3
  -- two consecutive run ends among the six letters, at odd distance
  obtain ⟨p,q,p1,pq,q1,odd,lt⟩ : ∃ p q : ℤ, a ≤ p ∧ p < q ∧ q ≤ a+5 ∧ (p+1).bodd = q.bodd ∧
      r p ≠ r q := by
    obtain ⟨p,p1,p2,p3⟩ : ∃ p, a ≤ p ∧ p ≤ a+2 ∧ r p ≠ r (p+1) := by
      rcases ends a with g | g | g
      · exact ⟨a,by omega,by omega,g⟩
      · exact ⟨a+1,by omega,by omega,by rwa [show a+1+1 = a+2 by ring]⟩
      · exact ⟨a+2,by omega,by omega,by rwa [show a+2+1 = a+3 by ring]⟩
    rcases h p p3 with _ | ⟨g1,g2,-⟩
    · exact ⟨p,p+1,p1,by omega,by omega,rfl,p3⟩
    · refine ⟨p,p+3,p1,by omega,by omega,?_,by rwa [← g2,← g1]⟩
      rw [Int.bodd_add,Int.bodd_add]; rfl
  rw [mass_block]
  have two : ms n (r p) (at3 y p)+ms n (r q) (at3 y q) ≤
      ∑ j ∈ Finset.range 6, ms n (r (a+j)) (at3 y (a+j)) := by
    have g := Finset.sum_le_sum_of_subset (f := fun j : ℕ => ms n (r (a+j)) (at3 y (a+j)))
      (show ({(p-a).toNat,(q-a).toNat} : Finset ℕ) ⊆ Finset.range 6 by
        intro j; simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_range]; omega)
    rw [Finset.sum_pair (by omega)] at g
    simpa only [show a+((p-a).toNat : ℤ) = p by omega,show a+((q-a).toNat : ℤ) = q by omega] using g
  refine le_trans ?_ (Nat.mul_le_mul_left 3 two)
  have rq : at3 y q = C3 (at3 y p) := by rw [← at3_succ]; funext i; unfold at3; rw [odd]
  have rs : at3 y s = at3 y p ∨ at3 y s = C3 (at3 y p) := by
    rw [← at3_succ]
    cases h1 : s.bodd <;> cases h2 : p.bodd
    · left; funext i; simp [at3,h1,h2]
    · right; funext i; simp [at3,h1,h2,Int.bodd_add]
    · right; funext i; simp [at3,h1,h2,Int.bodd_add]
    · left; funext i; simp [at3,h1,h2]
  have m1 := main n (at3 y p)
  have m2 := main n (C3 (at3 y p))
  rw [C3_C3] at m2
  rw [rq]
  unfold L3 S3 at m1 m2
  cases hp : r p <;> cases hq : r q <;> rw [hp,hq] at lt <;> simp only [ne_eq,not_true] at lt <;>
    rcases rs with e | e <;> rw [e] <;> cases r s <;> unfold ms <;> omega

/-! ### No bounded length ratio -/

/-- All first letters 3. -/
def th3 : ℕ → Bool := fun _ => true
/-- Alternating first letters, beginning with b. -/
def alt (b : Bool) : ℕ → Bool := fun i => i.bodd ^^ b

lemma ones (n : ℕ) : S3 n (C3 th3) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

lemma th_rec (n : ℕ) : L3 (n+3) th3 = 2*L3 (n+2) th3+L3 n th3+2 := by
  have a (n : ℕ) : L3 (n+1) th3 = 2*L3 n th3+L3 n (C3 th3) := L3_succ n th3
  have b (n : ℕ) : L3 (n+1) (C3 th3) = 2*S3 n (C3 th3)+S3 n th3 := by
    have := L3_succ n (C3 th3)
    rwa [tl_C,C3_C3] at this
  have c (n : ℕ) : S3 (n+1) th3 = L3 n th3 := rfl
  rw [a (n+2),b (n+1),ones,c]; ring

lemma alt_tl (b : Bool) : tl3 (alt b) = alt (!b) := by
  funext i; change ((i+1).bodd ^^ b) = (i.bodd ^^ !b); rw [Nat.bodd_succ]
  cases i.bodd <;> cases b <;> rfl
lemma alt_C (b : Bool) : C3 (alt b) = alt (!b) := by
  funext i; change (!(i.bodd ^^ b)) = (i.bodd ^^ !b); cases i.bodd <;> cases b <;> rfl

lemma alt_rec (n : ℕ) : S3 (n+2) (alt false) = L3 n (alt false) ∧
    S3 (n+3) (alt false) = 2*S3 (n+1) (alt false)+S3 n (alt false) := by
  have a (n : ℕ) : S3 (n+1) (alt false) = S3 n (alt true) := by
    rw [S3_succ,alt_tl]; rfl
  have b (n : ℕ) : S3 (n+1) (alt true) = L3 n (alt false) := by
    rw [S3_succ,alt_tl]; rfl
  have c (n : ℕ) : L3 (n+1) (alt false) = 2*S3 n (alt true)+S3 n (alt false) := by
    rw [L3_succ,alt_tl,alt_C]; rfl
  refine ⟨by rw [a,b],?_⟩
  rw [a (n+2),b (n+1),c,a]

open Real in
/-- **Theorem 6**, the last claim: the ratio of the lengths of a 3 with two rays grows at least like
(ω/φ)ⁿ, where ω³ = 2ω²+1, ω > 2.2, and φ is the golden ratio. -/
theorem no_ratio : ∃ ω : ℝ, ω^3 = 2*ω^2+1 ∧ 2.2 < ω ∧ 1 < ω/goldenRatio ∧ ∀ n : ℕ,
    (ω/goldenRatio)^n ≤ ω^2*goldenRatio^2*((L3 n th3 : ℝ)/L3 n (alt false)) := by
  obtain ⟨ω,⟨o1,o2⟩,ho⟩ : ∃ ω ∈ Set.Icc (2.2 : ℝ) 3, ω^3-2*ω^2-1 = 0 := by
    have := intermediate_value_Icc (show (2.2 : ℝ) ≤ 3 by norm_num)
      (f := fun x => x^3-2*x^2-1) (by fun_prop)
    exact this ⟨by norm_num,by norm_num⟩
  have ho : ω^3 = 2*ω^2+1 := by linarith
  have o1' : 2.2 < ω := lt_of_le_of_ne o1 fun q => by rw [← q] at ho; norm_num at ho
  have g0 := goldenRatio_pos
  have g2 := goldenRatio_lt_two
  have gs := goldenRatio_sq
  have o0 : 0 < ω := by linarith
  refine ⟨ω,ho,o1',by rw [one_lt_div g0]; linarith,fun n => ?_⟩
  have up : ∀ n : ℕ, ω^n ≤ ω^2*L3 n th3 := by
    have o2 : 1 ≤ ω^2 := one_le_pow₀ (by linarith)
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => change ω^0 ≤ ω^2*((1 : ℕ) : ℝ); simpa using o2
      | 1 => change ω^1 ≤ ω^2*((3 : ℕ) : ℝ); push_cast; nlinarith
      | 2 => change ω^2 ≤ ω^2*((9 : ℕ) : ℝ); push_cast; linarith
      | n+3 =>
        have a := ih (n+2) (by omega)
        have b := ih n (by omega)
        rw [th_rec,pow_add,ho]
        push_cast
        rw [pow_add] at a
        linarith
  have dn : ∀ n : ℕ, (S3 n (alt false) : ℝ) ≤ goldenRatio^n := by
    have g1 := one_lt_goldenRatio
    have g3 : goldenRatio^3 = 2*goldenRatio+1 := by rw [pow_succ,gs]; linarith
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => change ((1 : ℕ) : ℝ) ≤ _; simp
      | 1 => change ((1 : ℕ) : ℝ) ≤ _; simpa using g1.le
      | 2 => change ((1 : ℕ) : ℝ) ≤ _; rw [Nat.cast_one]; exact one_le_pow₀ g1.le
      | n+3 =>
        have a := ih (n+1) (by omega)
        have b := ih n (by omega)
        rw [(alt_rec n).2,pow_add,g3]
        push_cast
        rw [pow_succ] at a
        linarith
  have d := dn (n+2)
  rw [(alt_rec n).1,pow_add] at d
  have p : (0 : ℝ) < L3 n (alt false) := by
    have a := (main n (alt false)).2.2
    have pos : ∀ n y, 1 ≤ S3 n y := by
      intro n
      induction n with
      | zero => intro y; exact le_rfl
      | succ n ih =>
        intro y; rw [S3_succ]
        cases y 0
        · exact ih _
        · exact (ih _).trans (main n _).1
    exact_mod_cast (pos n (alt false)).trans (main n _).1
  have q := up n
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ (by positivity) p]
  have x1 := mul_le_mul q d p.le (by positivity)
  linarith

end Kol.Lc.Three
#print axioms Kol.Lc.Three.one_three
#print axioms Kol.Lc.Three.three_three
#print axioms Kol.Lc.Three.six_letters
#print axioms Kol.Lc.Three.no_ratio
