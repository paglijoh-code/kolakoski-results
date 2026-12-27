import ColMove
namespace Kol.Columns

lemma stretch {x y : ℕ} (h : x ≤ y) : P y ≤ P x + 2*(y-x) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih => rw [P_succ]; cases k y <;> simp [val] <;> omega

lemma envelope (rs : Word) (x : ℕ) :
    P^[rs.length] x ≤ cut rs x ∧ cut rs x < P^[rs.length] x + 2^rs.length := by
  induction rs using List.reverseRecOn with
  | nil => simp [cut]
  | append_singleton rs b ih =>
    have sn (p : Word) (y : ℕ) : cut (p ++ [b]) y = if b then P (cut p y)+1 else P (cut p y) := by
      induction p generalizing y with
      | nil => rfl
      | cons r p hp => rw [List.cons_append,cut,hp,cut]
    rw [sn,List.length_append,List.length_singleton,Function.iterate_succ_apply',pow_succ]
    have := stretch ih.1
    have := P_mono ih.1
    split <;> omega

lemma stride (m x : ℕ) : P^[m] (x+1) ≤ P^[m] x + 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ]
    have := stretch (P_iter_mono m (show x ≤ x+1 by omega))
    omega

lemma ceilCut (m n : ℕ) : ∃ x, n ≤ P^[m] x ∧ P^[m] x < n + 2^m := by
  have h : ∃ x, n ≤ P^[m] x := ⟨n,le_P_iter m n⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero =>
    rw [Function.iterate_fixed P_zero]
    have : 0 < 2^m := by positivity
    omega
  | succ x =>
    have l := Nat.find_min h (show x < Nat.find h by omega)
    have := stride m x
    omega

def Frequent (q : ℕ → Prop) (d : ℕ) := ∀ n, ∃ y, n ≤ y ∧ y < n+d ∧ q y

theorem gaps {t : Word} (h : Seed) (g : Fixed t) :
    Frequent (fun y => phs 13 y = t) (2^103) := by
  intro n
  obtain ⟨x,l,u⟩ := ceilCut 102 n
  obtain ⟨rs,r,e⟩ := full h g (phs 115 x) (length_phs _ _)
  have v := envelope rs x
  rw [r] at v
  refine ⟨cut rs x,by omega,by omega,?_⟩
  change phs 13 (cut rs x) = t
  rw [← actual,r]
  exact e

#print axioms seed
#print axioms neighbour
#print axioms gaps
end Kol.Columns
