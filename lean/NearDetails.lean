import NearTransfer

/-! The interval claim, the small initial gaps, and the finite maximum in near-hit-splits. -/
namespace Kol.Near
open Kol.Seeds Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads

def Steps (x : ℕ) : ℕ → ℕ → Prop
  | 0,z => x = z
  | j+1,z => ∃ y, Steps x j y ∧ (z = left y ∨ z = P y ∨ z = right y)

theorem possible {x : ℕ} (hx : 3 ≤ x) (j z : ℕ) :
    Steps x j z ↔ left^[j] x ≤ z ∧ z ≤ right^[j] x := by
  induction j generalizing z with
  | zero => simp [Steps,le_antisymm_iff]
  | succ j ih =>
    rw [Steps,Function.iterate_succ_apply',Function.iterate_succ_apply']
    constructor
    · rintro ⟨y,t,e⟩
      obtain ⟨l,r⟩ := (ih y).mp t
      have := lm l
      have := rm r
      unfold left right at *
      omega
    · rintro ⟨a,b⟩
      obtain ⟨y,l,r,e⟩ := parent_in (by have := grows hx j; omega) (iter_order le_rfl j) a b
      exact ⟨y,(ih y).mpr ⟨l,r⟩,e.elim (fun t => Or.inr (Or.inl t))
        (fun t => t.imp_right Or.inr)⟩

theorem gaps :
    left (left 4) + 1 = right 4 ∧ left (left 5) = right 5 ∧
    left (left 6) = right 6 + 1 ∧ left (left 7) = right 7 + 2 ∧
    seg (right 7) (left (left 7)) = [true,false] ∧
    left^[3] 7 = right^[2] 7 + 1 ∧ left^[4] 7 ≤ right^[3] 7 ∧
    left 3 = 4 ∧ right 3 = 6 ∧ left (left 3) = 5 := by decide +kernel

theorem gap_step {a b : ℕ} (r : b < a) :
    left a + 2 = right b + valsum (seg b a) := by
  have q := P_eq_add r.le
  have := le_P a
  unfold left right
  omega

theorem both_diverge {a : ℕ} (l : 3 ≤ a) (j : ℕ) :
    a+j ≤ left^[j] a ∧ a+j ≤ right^[j] a :=
  ⟨grows l j,(grows l j).trans (iter_order le_rfl j)⟩

theorem bounded_by_max (h : Later) :
    ∃ J : ℕ → ℕ, J 2 = 1 ∧ J 3 = 0 ∧
      (∀ a, 2 ≤ a → a ≤ 7 → ∃ f, Good (J a) f ∧ EqCol (f a) 3) ∧
      Transfer (2 + (Finset.Icc 2 7).sup J) := by
  obtain ⟨n,p⟩ := common h
  have q (a : ℕ) : ∃ j, (a = 2 → j = 1) ∧ (a = 3 → j = 0) ∧
      (2 ≤ a → a ≤ 7 → ∃ f, Good j f ∧ EqCol (f a) 3) := by
    by_cases a2 : a = 2
    · subst a; exact ⟨1,by simp,by simp,fun _ _ => ⟨P,mid,by rw [P_two]; exact fun _ => rfl⟩⟩
    by_cases a3 : a = 3
    · subst a; exact ⟨0,by simp,by simp,fun _ _ => ⟨id,stay,fun _ => rfl⟩⟩
    by_cases u : 2 ≤ a ∧ a ≤ 7
    · obtain ⟨j,f,_,g,e⟩ := p a u.1 u.2
      exact ⟨j,by simp [a2],by simp [a3],fun _ _ => ⟨f,g,e⟩⟩
    exact ⟨0,by simp [a2],by simp,fun l r => (u ⟨l,r⟩).elim⟩
  choose J t using q
  refine ⟨J,(t 2).1 rfl,(t 3).2.1 rfl,fun a => (t a).2.2,?_⟩
  apply transfer_of_routes
  intro a l r
  obtain ⟨f,g,e⟩ := (t a).2.2 l r
  exact ⟨J a,f,Finset.le_sup (f := J) (Finset.mem_Icc.mpr ⟨l,r⟩),g,e⟩

#print axioms possible
#print axioms bounded_by_max
end Kol.Near
