import AgeEarlier

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}

def L (a i : ℕ) := left^[i] a
def R (a d i : ℕ) := right^[i] (a+d)
def Touch (a d i : ℕ) := L a (i+1) ≤ R a d i
def Apart (a d i : ℕ) := R a d i + 6 ≤ L a (i+1)
def Growing (a d : ℕ) := ∀ w, ∃ N, ∀ i ≥ N, L a (i+1)+w ≤ R a d i

lemma Ls (a i : ℕ) : L a (i+1) = left (L a i) := Function.iterate_succ_apply' _ _ _
lemma Rs (a d i : ℕ) : R a d (i+1) = right (R a d i) := Function.iterate_succ_apply' _ _ _

lemma expand (h : x ≤ y) : y-x+(y-x)/3+P x ≤ P y := by
  have := P_growth h
  have aux := P_mono h
  omega

lemma apart_step (h : Apart a d i) : Apart a d (i+1) := by
  unfold Apart at *
  rw [Rs,Ls a (i+1)]
  have := expand (show R a d i ≤ L a (i+1) by omega)
  unfold left right
  omega

theorem never (h : Apart a d i) : ¬ Growing a d := by
  intro g
  obtain ⟨N,hN⟩ := g 0
  have aux (j : ℕ) : Apart a d (i+j) := by
    induction j with
    | zero => exact h
    | succ j ih => exact apart_step ih
  have e := aux N
  unfold Apart at e
  specialize hN (i+N) (by omega)
  omega

theorem forever (ha : 4 ≤ a) (h : Touch a d i) : Growing a d := by
  have aux (j : ℕ) : L a (i+j+1)+2*j ≤ R a d (i+j) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [← Nat.add_assoc,Ls a (i+j+1),Rs]
      have := expand (show L a (i+j+1) ≤ R a d (i+j) by omega)
      have pos : 1 ≤ L a (i+j+1) := by
        unfold L
        have := grows (show 3 ≤ a by omega) (i+j+1)
        omega
      have lo := le_P (L a (i+j+1))
      unfold left right
      omega
  intro w
  refine ⟨i+w,?_⟩
  intro n hn
  have := aux (n-i)
  rw [Nat.add_sub_of_le (by omega)] at this
  omega

def trace : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,0,1,7,6),(4,1,0,5,5),(5,0,1,8,8),(5,1,0,6,6),
   (6,0,2,16,16),(6,1,1,11,11),(7,0,3,28,28),(7,1,1,13,13),
   (8,0,3,33,33),(8,1,2,24,23),(9,0,11,994,994),(9,1,6,133,133),
   (10,0,7,200,206),(10,1,3,43,42),(11,0,4,65,71),(11,1,4,72,71),
   (12,0,0,12,18),(12,1,3,50,56),(13,0,0,13,19),(13,1,1,22,28),
   (14,0,0,14,20),(14,1,3,56,62)]

def checkRow (a d i r l : ℕ) : Bool :=
  decide (R a d i = r ∧ L a (i+1) = l ∧ r ≤ 994 ∧ l ≤ 994 ∧
    ((a ≤ 9+2*d ∧ l ≤ r) ∨ (9+2*d < a ∧ r+6 ≤ l))) &&
  (List.range i).all fun j => decide (R a d j < L a (j+1) ∧ L a (j+1) < R a d j+6)

theorem rows : trace.all fun (a,d,i,r,l) => checkRow a d i r l := by native_decide

lemma covers : ∀ a : Fin 11, ∀ d : Fin 2, trace.any fun p =>
    p.1 == a.val+4 && p.2.1 == d.val := by decide +kernel

theorem classification (ha : 4 ≤ a) (hd : d ≤ 1) : Growing a d ↔ a ≤ 9+2*d := by
  by_cases h : 15 ≤ a
  · have z := expand h
    have c : P 15 = 23 := by decide
    have e : Apart a d 0 := by
      change a+d+6 ≤ P a-1
      omega
    exact iff_of_false (never e) (by omega)
  have p := covers ⟨a-4,by omega⟩ ⟨d,by omega⟩
  obtain ⟨⟨b,e,j,r,l⟩,q,u⟩ := List.any_eq_true.mp p
  simp only [Bool.and_eq_true_iff,beq_iff_eq,Nat.sub_add_cancel ha] at u
  obtain ⟨rfl,rfl⟩ := u
  have v : checkRow b e j r l := List.all_eq_true.mp rows _ q
  unfold checkRow at v
  obtain ⟨er,el,_,_,f⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
  rcases f with ⟨le,t⟩|⟨gt,t⟩
  · exact iff_of_true (forever ha (i := j) (by unfold Touch; omega)) le
  · exact iff_of_false (never (i := j) (by unfold Apart; omega)) (by omega)

#print axioms classification
end Kol.Ages
