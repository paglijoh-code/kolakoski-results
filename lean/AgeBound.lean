import AgeExit

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}

def march (target : Word) : ℕ → ℕ → Word → Bool
  | 0,_,v => v != target
  | n+1,x,v => v != target && march target n (x+1) (Dek.cr 17 (k x) v)

def fresh (a : ℕ) := march (Bridge.bits 17 a) (995-(a+1)) (a+1) (Bridge.bits 17 (a+1))

theorem sweep : (List.range 8).all fun j => fresh (j+4) := by native_decide

lemma reach {v : Word} (p : march v n x (phs 17 x)) (lo : x ≤ y) (hi : y ≤ x+n) :
    phs 17 y ≠ v := by
  induction n generalizing x with
  | zero =>
    rw [show y=x by omega]
    simpa [march] using p
  | succ n ih =>
    rw [march,Bool.and_eq_true_iff,Dek.cr_phs] at p
    by_cases eq : y = x
    · subst y; simpa using p.1
    exact ih p.2 (by omega) (by omega)

theorem fresh17 (ha : 4 ≤ a) (hb : a ≤ 11) (ay : a < y) (hy : y ≤ 995) :
    phs 17 y ≠ phs 17 a := by
  have t := List.all_eq_true.mp sweep (a-4) (List.mem_range.mpr (by omega))
  change fresh (a-4+4) = true at t
  rw [Nat.sub_add_cancel ha,fresh,Bridge.bits_eq,Bridge.bits_eq] at t
  exact reach t ay (by omega)

theorem endpoints :
    (List.range 10).map (fun i => right^[i+1] 12) =
      [20,31,47,72,109,165,249,374,563,847] ∧ right^[10] 12 = 847 := by native_decide

lemma rightMono (x : ℕ) : Monotone fun i : ℕ => right^[i] x := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact (le_P _).trans (Nat.le_succ _)

theorem firstTen (ha : 4 ≤ a) (hd : d ≤ 1) (g : Growing a d)
    (pos : 1 ≤ i) (small : i ≤ 10) (l : L a i ≤ y) (r : y ≤ R a d i) :
    phs 17 y ≠ phs 17 a := by
  have b := (classification ha hd).mp g
  have p : a+i ≤ L a i := grows (by omega) i
  have q : R a d i ≤ right^[10] 12 :=
    (rm.iterate i (show a+d ≤ 12 by omega)).trans (rightMono 12 small)
  rw [endpoints.2] at q
  exact fresh17 ha (by omega) (by omega) (by omega)

#print axioms firstTen
end Kol.Ages
