import EndRun

namespace Kol.EndsTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
variable {a b c d e i j x y z r q n m N : ℕ}

def Rule (S : ℕ → Prop) (n : ℕ) := ∀ q ≥ n, ∀ x, S x →
  Late q x x → Late q (x+2) (x+2) → Late q x (x+2)
def Test (S : ℕ → Prop) := ∃ n ≥ 1, Rule S n
def D := Test (fun x => 5 ≤ x ∧ Double x)
def J (a : ℕ) := Test (fun x => a ≤ x)

lemma Test.sub {S T : ℕ → Prop} (p : Test S) (s : ∀ x, T x → S x) : Test T := by
  obtain ⟨n,l,h⟩ := p
  exact ⟨n,l,fun q u x v => h q u x (s x v)⟩

lemma Test.pair {S : ℕ → Prop} (p : Test S) (s : S x) (l : B x) (r : B (x+2)) :
    Strong x (x+2) := by
  obtain ⟨n,_,h⟩ := p
  exact fun q => (h (q+n) (by omega) x s (l _) (r _)).down (by omega)

lemma J.down (p : J a) (h : a ≤ b) : J b := Test.sub p (fun _ l => h.trans l)
lemma J.doubles (p : J 5) : D := Test.sub p (fun _ l => l.1)

lemma next (l : 5 ≤ x) (t : TouchTwo x) :
    ∃ i, k i = true ∧ i ≤ x ∧ x ≤ i+1 ∧ x+1 ≤ P i := by
  have u := left_grows (show 3 ≤ x-1 by omega)
  unfold left at u
  have v := P_mono (Nat.sub_le x 1)
  rcases t with h|h
  · exact ⟨x,h,le_rfl,by omega,by omega⟩
  · exact ⟨x-1,h,by omega,by omega,by omega⟩

theorem adjacent (p : D) (l : 5 ≤ x) (t : TouchTwo x) : B x := by
  obtain ⟨n,h,r⟩ := p
  obtain ⟨M,g⟩ := Strips.cutoff n
  have step (k : ℕ) : ∀ y, 5 ≤ y → TouchTwo y → M ≤ y+k → Late (n+k) y y := by
    induction k with
    | zero => exact fun y _ _ u => cut.mpr (g y u)
    | succ k ih =>
      intro y a b c
      obtain ⟨i,e,z,w,f⟩ := next a b
      have d := (run e).1
      obtain ⟨s,u⟩ := edges d (by omega)
      have q := r (n+k) (by omega) (P i) ⟨by omega,d⟩ (ih _ (by omega) s (by omega))
        (ih _ (by omega) u (by omega))
      exact (Late.doubleBack e q).sub z le_rfl w
  exact fun q => (step (M+q) x l t (by omega)).down (by omega)

theorem six (p : D) : Strong 5 6 := by
  have e : k 5 = true := by decide
  have d := (run e).1
  have h : 5 ≤ P 5 := le_P _
  obtain ⟨l,r⟩ := edges d (by omega)
  have z := Test.pair p (x := P 5) ⟨h,d⟩ (adjacent p h l) (adjacent p (by omega) r)
  exact fun q => (Late.doubleBack e (z q)).down (by omega)

#print axioms adjacent
#print axioms six
end Kol.EndsTest
