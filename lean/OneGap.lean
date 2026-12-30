import GapReach
import GapChain

/-! one-defect: gap words that stay positive forever, from the first one on, and three local
exclusions in K. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d x y z r q n m N M B t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

namespace Gap

def Z : List Bool := [false,false,true,false,false]
def V : List Bool := [false,true,false,true,false]

def highCheck : Bool := all5 fun w => !(short w) || !(decide (7 ≤ rk w)) ||
  w == D || w == X || w == Y || w == Z || w == V
lemma high_check : highCheck = true := by decide +kernel

lemma high {w : List Bool} (h : short w = true) (r : 7 ≤ rk w) :
    w = D ∨ w = X ∨ w = Y ∨ w = Z ∨ w = V := by
  have b := h
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at b
  have p := all5_spec high_check b.1.2 b.2
  simpa only [h,r,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,
    or_assoc] using p

variable {c : ℕ → Bool} {w : ℕ → List Bool}

/-- If the word is eventually one of the three, its rank was at least seven from the start. -/
theorem from_start (next : ∀ t, w (t+1) = step (c t) (w t)) (good : ∀ t, ok (w t) = true)
    (pos : ∀ t, 1 ≤ (w t).length)
    (nine : ∀ t, 9 ≤ (w t).length → (w t).length < (w (t+1)).length)
    (ev : ∃ T, ∀ t ≥ T, w t = D ∨ w t = X ∨ w t = Y) (t : ℕ) :
    short (w t) = true ∧ 7 ≤ rk (w t) := by
  obtain ⟨T,hT⟩ := ev
  have three (t : ℕ) (h : 6 ≤ (w t).length) :
      (w t).length ≤ (w (t+1)).length ∧ (w t).length < (w (t+3)).length := by
    by_cases g : (w t).length ≤ 8
    · have := grow (c := c t) (d := c (t+1)) (e := c (t+2)) h g (good t) (by rw [← next]; exact good _)
        (by rw [← next,← next]; exact good _) (by rw [← next,← next,← next]; exact good _)
      rwa [← next,← next,← next] at this
    · have a := nine t (by omega)
      have b := nine (t+1) (by omega)
      have d := nine (t+2) (by rw [show t+1+1 = t+2 by omega] at b; omega)
      rw [show t+1+1 = t+2 by omega] at b
      rw [show t+2+1 = t+3 by omega] at d
      omega
  have five (t : ℕ) : (w t).length ≤ 5 := by
    by_contra! h
    have climb (n : ℕ) : 6+n ≤ (w (t+3*n)).length := by
      induction n with
      | zero => exact h
      | succ n ih =>
        have := (three (t+3*n) (by omega)).2
        rw [show t+3*(n+1) = t+3*n+3 by omega]
        omega
    have g := climb T
    have : (w (t+3*T)).length = 4 := by
      rcases hT (t+3*T) (by omega) with e | e | e <;> rw [e] <;> rfl
    omega
  have sh (t : ℕ) : short (w t) = true := by
    simp only [short,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨good t,pos t⟩,five t⟩
  have anti : Antitone fun t => rk (w t) := antitone_nat_of_succ_le fun t => by
    rw [next]
    exact edge (sh t) (by rw [← next]; exact sh _)
  refine ⟨sh t,?_⟩
  have l : rk (w (max t T)) ≤ rk (w t) := anti (le_max_left t T)
  have e : rk (w (max t T)) = 7 := by
    rcases hT _ (le_max_right t T) with e | e | e <;> rw [e] <;> decide
  omega

/-- The steps that keep the rank at least seven. -/
lemma steps {w : List Bool} {c : Bool} (h : w = D ∨ w = X ∨ w = Y ∨ w = Z)
    (r : 7 ≤ rk (step c w)) :
    (w = D ∧ c = false ∧ step c w = X) ∨ (w = D ∧ c = true ∧ step c w = Y) ∨
    (w = X ∧ c = false ∧ step c w = D) ∨ (w = Y ∧ c = true ∧ step c w = D) ∨
    (w = Z ∧ c = true ∧ step c w = D) := by
  revert r
  rcases h with rfl | rfl | rfl | rfl <;> cases c <;> decide

/-! Local exclusions. -/

def t3 : List Bool → Bool
  | a :: b :: c :: _ => !(a == b && b == c)
  | _ => true
def t5 : List Bool → Bool
  | a :: b :: c :: d :: e :: _ => !(a != b && b != c && c != d && d != e)
  | _ => true
def t6 : List Bool → Bool
  | a :: b :: c :: d :: e :: f :: _ => !(a == b && b != c && c == d && d != e && e == f)
  | _ => true
def fine : List Bool → Bool
  | [] => true
  | a :: w => t3 (a :: w) && t5 (a :: w) && t6 (a :: w) && fine w

end Gap

/-- The run containing a site. -/
lemma run_of (x : ℕ) : ∃ i, P i ≤ x ∧ x < P (i+1) ∧ k x = i.bodd := by
  have ex : ∃ i, x < P (i+1) := ⟨x,by have := le_P (x+1); omega⟩
  have l : P (Nat.find ex) ≤ x := by
    rcases h : Nat.find ex with _ | i
    · rw [P_zero]; omega
    · exact not_lt.mp (Nat.find_min ex (show i < Nat.find ex by omega))
  have g := Nat.find_spec ex
  refine ⟨_,l,g,?_⟩
  have s := P_succ (Nat.find ex)
  rcases Nat.eq_or_lt_of_le l with e | l'
  · exact (congrArg k e.symm).trans (k_P _)
  · cases h : k (Nat.find ex) with
    | false => rw [h] at s; simp only [val,Bool.false_eq_true,ite_false] at s; omega
    | true =>
      rw [h] at s
      simp only [val,ite_true] at s
      exact (congrArg k (show x = P (Nat.find ex)+1 by omega)).trans (k_P_succ h)

lemma run_start (h : k x ≠ k (x+1)) : ∃ i, P i = x+1 := by
  obtain ⟨i,l,g,e⟩ := run_of x
  obtain ⟨j,l',g',e'⟩ := run_of (x+1)
  refine ⟨j,?_⟩
  by_contra ne
  have : i = j := by
    have a : i < j+1 := P_lt_iff.mp (by omega)
    have b : j < i+1 := P_lt_iff.mp (by omega)
    omega
  subst this
  exact h (e.trans e'.symm)

lemma single_iff (i : ℕ) : k (P i) ≠ k (P i+1) → P (i+1) = P i+1 := fun h => by
  have n := next_double i
  have : k i = false := by
    cases e : k i with
    | false => rfl
    | true => exact (h (n.mp e).symm).elim
  rw [P_succ,this]; rfl

lemma double_iff (i : ℕ) : k (P i) = k (P i+1) → P (i+1) = P i+2 ∧ k i = true := fun h => by
  have e := (next_double i).mpr h.symm
  exact ⟨by rw [P_succ,e]; rfl,e⟩

lemma no_alt (x : ℕ) : ¬ (k x ≠ k (x+1) ∧ k (x+1) ≠ k (x+2) ∧ k (x+2) ≠ k (x+3) ∧
    k (x+3) ≠ k (x+4)) := by
  rintro ⟨h1,h2,h3,h4⟩
  obtain ⟨i,e⟩ := run_start h1
  have a := single_iff i (by rw [e]; exact h2)
  have b := single_iff (i+1) (by rw [a,e]; exact h3)
  have c := single_iff (i+2) (by rw [b,a,e]; exact h4)
  have pa := P_succ i
  have pb := P_succ (i+1)
  have pc := P_succ (i+2)
  rw [show i+2+1 = i+1+1+1 by omega] at *
  have n := no_111 i
  revert n
  cases h : k i <;> cases h' : k (i+1) <;> cases h'' : k (i+2) <;>
    simp_all [val]

lemma no_doubles (x : ℕ) : ¬ (k x = k (x+1) ∧ k (x+1) ≠ k (x+2) ∧ k (x+2) = k (x+3) ∧
    k (x+3) ≠ k (x+4) ∧ k (x+4) = k (x+5)) := by
  rintro ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨i,l,g,e⟩ := run_of x
  have st : P i = x := by
    by_contra ne
    have hx : P i+1 = x := by
      have := P_succ i; cases h : k i <;> simp only [h,val,Bool.false_eq_true,ite_false,ite_true] at this <;> omega
    have hd : P (i+1) = x+1 := by
      have := P_succ i; cases h : k i <;> simp only [h,val,Bool.false_eq_true,ite_false,ite_true] at this <;> omega
    have := k_P (i+1)
    rw [hd,← h1,e] at this
    simp at this
  have a := double_iff i (by rw [st]; exact h1)
  have b := double_iff (i+1) (by rw [a.1,st]; exact h3)
  have c := double_iff (i+2) (by rw [show i+2 = i+1+1 by omega,b.1,a.1,st]; exact h5)
  have n := no_222 i
  rw [a.2,b.2,c.2] at n
  simp at n

lemma fine_seg (n x : ℕ) : Gap.fine (seg x (x+n)) = true := by
  have at3 (n x : ℕ) : Gap.t3 (seg x (x+n)) = true := by
    match n with
    | 0 => simp [seg_self,Gap.t3]
    | 1 => simp [seg_single,Gap.t3]
    | 2 => rw [seg_cons (by omega),show x+2 = x+1+1 by omega,seg_single]; rfl
    | n+3 =>
      rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega)]
      have a := no_111 x
      have b := no_222 x
      simp only [Gap.t3,show x+1+1 = x+2 by omega]
      revert a b
      cases k x <;> cases k (x+1) <;> cases k (x+2) <;> decide
  have at5 (n x : ℕ) : Gap.t5 (seg x (x+n)) = true := by
    by_cases s : n < 5
    · have l : (seg x (x+n)).length < 5 := by rw [length_seg]; omega
      generalize seg x (x+n) = w at l
      match w,l with
      | [],_ => rfl
      | [_],_ => rfl
      | [_,_],_ => rfl
      | [_,_,_],_ => rfl
      | [_,_,_,_],_ => rfl
    · rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
        seg_cons (by omega)]
      have a := no_alt x
      simp only [Gap.t5,show x+1+1 = x+2 by omega,show x+2+1 = x+3 by omega,
        show x+3+1 = x+4 by omega]
      revert a
      cases k x <;> cases k (x+1) <;> cases k (x+2) <;> cases k (x+3) <;> cases k (x+4) <;> decide
  have at6 (n x : ℕ) : Gap.t6 (seg x (x+n)) = true := by
    by_cases s : n < 6
    · have l : (seg x (x+n)).length < 6 := by rw [length_seg]; omega
      generalize seg x (x+n) = w at l
      match w,l with
      | [],_ => rfl
      | [_],_ => rfl
      | [_,_],_ => rfl
      | [_,_,_],_ => rfl
      | [_,_,_,_],_ => rfl
      | [_,_,_,_,_],_ => rfl
    · rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
        seg_cons (by omega),seg_cons (by omega)]
      have a := no_doubles x
      simp only [Gap.t6,show x+1+1 = x+2 by omega,show x+2+1 = x+3 by omega,
        show x+3+1 = x+4 by omega,show x+4+1 = x+5 by omega]
      revert a
      cases k x <;> cases k (x+1) <;> cases k (x+2) <;> cases k (x+3) <;> cases k (x+4) <;>
        cases k (x+5) <;> decide
  induction n generalizing x with
  | zero => simp [seg_self,Gap.fine]
  | succ n ih =>
    have a := at3 (n+1) x
    have b := at5 (n+1) x
    have c := at6 (n+1) x
    have d := ih (x+1)
    rw [show x+1+n = x+(n+1) by omega] at d
    rw [seg_cons (by omega)] at a b c ⊢
    simp only [Gap.fine,a,b,c,d,Bool.and_self]

#print axioms fine_seg
#print axioms Gap.from_start
end Kol.Pairs
