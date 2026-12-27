import RayLate

/-! Marked pieces covering late rows when there are finitely many marks. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def Strong (x y : ℕ) := ∀ B, ∃ d ≥ B, Whole x y d

lemma Strong.sub (p : Strong a b) (l : a ≤ x) (q : x ≤ y) (r : y ≤ b) :
    Strong x y := by
  intro B
  obtain ⟨d,h,t⟩ := p B
  exact ⟨d,h,fun n => (t n).inner l q r⟩

lemma finiteTail (f : ¬ InfiniteMarks) : ∃ a ≥ 4, ∀ x ≥ a, ∀ B, ∃ y ≥ B, Tie x y := by
  have : Finite (Set.range mark) := not_infinite_iff_finite.mp f
  obtain ⟨A,q⟩ := repeatKey (fun i => (⟨mark i,i,rfl⟩ : Set.range mark))
  refine ⟨A+4,by omega,?_⟩
  intro x h B
  obtain ⟨y,l,e⟩ := q x (by omega) B
  exact ⟨y,l,fun n => congrFun (congrArg Subtype.val e.symm) n⟩

lemma strongPad (ha : 3 ≤ a) (p : ∀ B, ∃ y ≥ B, Tie a y) (n : ℕ) :
    Strong (L a n) (R a 0 n) := by
  intro B
  obtain ⟨y,h,t⟩ := p (L a n+B+1)
  have l := LL ha n
  obtain ⟨d,z,e,_⟩ := within ha (by omega) t n
  have := LL (show 3 ≤ y by omega) n
  exact ⟨d,by omega,z⟩

lemma overlap (n : ℕ) (hn : 1 ≤ n) (x : ℕ) : L (x+1) n ≤ R x 0 n := by
  cases n with
  | zero => omega
  | succ n =>
    have z := BDK.P_step x
    exact iter_order (show left (x+1) ≤ right x by unfold left right; omega) n

lemma cover (n : ℕ) (hn : 1 ≤ n) (lo : P^[n] a ≤ x) (hi : x < P^[n] (P a)) :
    ∃ z, Band a z ∧ L z n ≤ x ∧ x < R z 0 n := by
  have ex : ∃ z, x < P^[n] z := ⟨P a,hi⟩
  let z := Nat.find ex
  have h : x < P^[n] z := Nat.find_spec ex
  have r : z ≤ P a := Nat.find_min' ex hi
  have l : a < z := by
    by_contra! e
    exact h.not_ge ((P_iter_mono n e).trans lo)
  by_cases p : x < R (z-1) 0 n
  · have q : P^[n] (z-1) ≤ x := le_of_not_gt (Nat.find_min ex (show z-1 < z by omega))
    exact ⟨z-1,⟨by omega,by omega⟩,(center (z-1) 0 n).1.trans q,p⟩
  · have b := overlap n hn (z-1)
    rw [Nat.sub_add_cancel (by omega)] at b
    exact ⟨z,⟨l.le,r⟩,by omega,h.trans_le (center z 0 n).2⟩

lemma interlace (h : Row i a) (n : ℕ) :
    Kol.u (i+n) ≤ P^[n] a ∧ P^[n] a < Kol.u (i+n+1) := by
  have mono : StrictMono P := fun _ _ l => BDK.P_lt l
  have l := P_iter_mono n h.1
  have r := mono.iterate n h.2
  rw [u_add] at l r
  rw [show i+1+n = i+n+1 by omega] at r
  exact ⟨l,r⟩

theorem coverRow (h : Row i a) (hn : 1 ≤ n) (p : Row (i+n+1) x) :
    ∃ j z, (j = n ∨ j = n+1) ∧ Band a z ∧ L z j ≤ x ∧ x < R z 0 j := by
  obtain ⟨l,r⟩ := p
  have h1 := (interlace h n).2
  have h2 := (interlace h (n+2)).1
  rw [show i+(n+2) = i+n+1+1 by omega] at h2
  by_cases e : x < P^[n+1] a
  · rw [Function.iterate_succ_apply] at e
    obtain ⟨z,t⟩ := cover n hn (by omega : P^[n] a ≤ x) e
    exact ⟨n,z,Or.inl rfl,t⟩
  · have z := r.trans_le h2
    rw [Function.iterate_succ_apply] at z
    obtain ⟨v,t⟩ := cover (n+1) (by omega) (le_of_not_gt e) z
    exact ⟨n+1,v,Or.inr rfl,t⟩

#print axioms coverRow
end Kol.Strips
