import ColJoint

namespace Kol.Columns
open Finset
abbrev D : ℕ := 256869301

def Block (q : ℕ → Prop) (m a : ℕ) :=
  ∃ h < m, ∃ z, P^[h] a < z ∧ z < P^[h] (a+D) ∧ q z

lemma height {i j x : ℕ} (h : i < j) : P^[i] (P x) ≤ P^[j] x := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from h)
  rw [e,Function.iterate_add_apply,Function.iterate_succ_apply]
  exact P_iter_mono i (P_mono (le_P_iter r x))

lemma separate {a b i j x : ℕ} (l : x ≤ a) (r : b+D ≤ P x)
    (u : x ≤ b) (v : a+D ≤ P x) (e : a+D ≤ b) :
    P^[i] (a+D) ≤ P^[j] b ∨ P^[j] (b+D) ≤ P^[i] a := by
  rcases lt_trichotomy i j with t|t|t
  · exact .inl ((P_iter_mono i v).trans ((height t).trans (P_iter_mono j u)))
  · subst i; exact .inl (P_iter_mono j e)
  · exact .inr ((P_iter_mono j r).trans ((height t).trans (P_iter_mono i l)))

theorem countBlocks {q : ℕ → Prop} [DecidablePred q] {x m : ℕ}
    (h : ∀ a ≥ x, Block q m a) :
    (P x-x)/D ≤ ((Ioo x (P^[m] x)).filter q).card := by
  let n := (P x-x)/D
  let a := fun i => x+i*D
  have lo (i) : x ≤ a i := Nat.le_add_right _ _
  have hi (i) (t : i ∈ range n) : a i+D ≤ P x := by
    have b := Nat.mul_le_mul_right D (show i+1 ≤ n from mem_range.mp t)
    rw [Nat.succ_mul] at b
    have f : n*D ≤ P x-x := Nat.div_mul_le_self _ _
    have := le_P x
    unfold a
    omega
  unfold Block at h
  have w (i) := h (a i) (lo i)
  choose j t z p using w
  have mem (i) (u : i ∈ range n) : z i ∈ (Ioo x (P^[m] x)).filter q :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨((lo i).trans (le_P_iter _ _)).trans_lt (p i).1,
      (p i).2.1.trans_le ((P_iter_mono _ (hi i u)).trans (height (t i)))⟩,(p i).2.2⟩
  have ne (i k) (u : i ∈ range n) (v : k ∈ range n) (b : i < k) : z i ≠ z k := by
    have f := Nat.mul_le_mul_right D (show i+1 ≤ k from b)
    rw [Nat.succ_mul] at f
    have d : a i+D ≤ a k := by unfold a; omega
    have r := separate (i := j i) (j := j k) (lo i) (hi k v) (lo k) (hi i u) d
    have := p i
    have := p k
    omega
  change n ≤ _
  rw [← card_range n]
  apply card_le_card_of_injOn z mem
  intro i u k v e
  exact le_antisymm (le_of_not_gt fun b => ne k i v u b e.symm)
    (le_of_not_gt fun b => ne i k u v b e)

lemma jointBlock {a : ℕ} (l : 4 < a) (b : Block (fun y => phs 16 y = bits4) 45 a) :
    Block joint 48 a := by
  obtain ⟨h,u,y,r,t,e⟩ := b
  have strict : StrictMono P := by
    intro i j hij
    have := Ages.expand (le_of_lt hij)
    omega
  have m := strict.iterate 3
  refine ⟨3+h,by omega,P^[3] y,?_,?_,site15 ((l.trans_le (le_P_iter h a)).trans r) e⟩
  · rw [Function.iterate_add_apply]; exact m r
  · rw [Function.iterate_add_apply]; exact m t

#print axioms countBlocks
#print axioms jointBlock
end Kol.Columns
