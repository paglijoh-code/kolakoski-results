import OneRange

/-! one-defect: short defects are contacts, single chains, and the case in which cut 5 has
supply. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d e f x y z q p n m N B t a' b' x' z' : ℕ}

/-- A defect: a word of length two or three at a fixed place after a cut ≥ 4, without supply,
although deleting either end letter gives supply. -/
structure Short (x z : ℕ) : Prop where
  start : 4 ≤ x
  len : z = x+2 ∨ z = x+3
  bad : ¬ Supply x z
  left : Supply (x+1) z
  right : Supply x (z-1)

/-- The maximal supplied intervals after a cut ≥ 4 are the iterated pads of [p,q], and (x,z] is
the only defect. -/
structure Chain (p q x z : ℕ) : Prop where
  list : ∀ a b, Mx Supply a b ↔ ∃ t, a = Kol.ReturnGaps.left^[t] p ∧
    b = Kol.ReturnGaps.right^[t] q
  defect : ∀ x' z', Short x' z' ↔ x' = x ∧ z' = z

lemma supply_sub (h : Supply a b) (l : a ≤ x) (m : x ≤ y) (u : y ≤ b) : Supply x y :=
  sup_supply.sub a b x y h l m u

section
variable (A : ¬ Supply 3 3)
include A

lemma Contact.short (h : Contact a b a' b') : Short (a'-1) (b+1) := by
  obtain ⟨n,o⟩ := h
  have a4 := n.1.1
  have l := n.2.2.1
  have bb := n.1.lt n.2.1 l
  refine ⟨by omega,by omega,fun s => ?_,?_,?_⟩
  · obtain ⟨c,d,h1,h2,m⟩ := cover A sup_supply (by omega) (by omega) s
    rcases n.2.2.2 c d m with g | g
    · rcases Nat.eq_or_lt_of_le g with e | e
      · subst e; have := m.first n.1; omega
      · have := m.lt n.1 e; omega
    · omega
  · rw [Nat.sub_add_cancel (by omega)]
    exact supply_sub n.2.1.2.2.1 le_rfl (by omega) (by omega)
  · exact supply_sub n.1.2.2.1 (by omega) (by omega) (by omega)

lemma Short.contact (h : Short x z) : ∃ a b', Contact a (z-1) (x+1) b' := by
  have x4 := h.start
  have len := h.len
  obtain ⟨c,d,c1,d1,m⟩ := cover A sup_supply x4 (by omega) h.right
  obtain ⟨e,f,e1,f1,g⟩ := cover A sup_supply (by omega) (by omega) h.left
  have d2 : d = z-1 := by
    by_contra ne
    exact h.bad (supply_sub m.2.2.1 c1 (by omega) (by omega))
  have e2 : e = x+1 := by
    by_contra ne
    exact h.bad (supply_sub g.2.2.1 (by omega) (by omega) f1)
  subst d2 e2
  refine ⟨c,f,⟨m,g,by omega,fun u v w => ?_⟩,by omega⟩
  by_contra! l
  have := m.lt w l.1
  exact h.bad (supply_sub w.2.2.1 (by omega) (by omega) (by omega))

/-- One contact in a single chain fixes all intervals and the defect. -/
theorem single_chain (m : Mx Supply a b) (first : ∀ c d, Mx Supply c d → a ≤ c) (n : ℕ)
    (nx : ∀ t ≤ n, Nx Supply (left^[t] a) (right^[t] b) (left^[t+1] a) (right^[t+1] b))
    (pos : ∀ t < n, right^[t] b < left^[t+1] a)
    (con : left^[n+1] a = right^[n] b ∨ left^[n+1] a+1 = right^[n] b) :
    Chain a b (left^[n+1] a-1) (right^[n] b+1) := by
  have a3 : 3 ≤ a := by have := m.1; omega
  have far : ∀ s, Nx Supply (left^[n+s] a) (right^[n+s] b) (left^[n+s+1] a) (right^[n+s+1] b) ∧
      left^[n+s+1] a ≤ right^[n+s] b := by
    intro s
    induction s with
    | zero => exact ⟨nx n le_rfl,by change left^[n+1] a ≤ right^[n] b; omega⟩
    | succ s ih =>
      have := ih.1.pad_touch A sup_supply ih.2
      simp only [← Function.iterate_succ_apply' left,← Function.iterate_succ_apply' right] at this
      exact this
  have all : ∀ t, Nx Supply (left^[t] a) (right^[t] b) (left^[t+1] a) (right^[t+1] b) := by
    intro t
    rcases Nat.lt_or_ge n t with l | l
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l.le
      exact (far s).1
    · exact nx t l
  have wide : ∀ t > n, left^[t+1] a+2 ≤ right^[t] b := by
    intro t l
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ t from l)
    have h := P_mono (far s).2
    rw [show n+1+s = n+s+1 by omega,Function.iterate_succ_apply' left (n+s+1),
      Function.iterate_succ_apply' right (n+s)]
    have := left_iter_ge a3 (n+s+1)
    have := le_P (left^[n+s+1] a)
    change P _-1+2 ≤ P _+1
    omega
  have list : ∀ c d, Mx Supply c d → ∃ t, c = left^[t] a ∧ d = right^[t] b := by
    intro c d g
    classical
    have ex : ∃ t, c < left^[t+1] a := ⟨c,by have := left_iter_ge a3 (c+1); omega⟩
    have h1 := Nat.find_spec ex
    have h2 : left^[Nat.find ex] a ≤ c := by
      rcases Nat.eq_zero_or_pos (Nat.find ex) with e | e
      · rw [e]; exact first c d g
      · have := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
        rw [Nat.sub_add_cancel e] at this
        omega
    generalize Nat.find ex = t at h1 h2
    have e : c = left^[t] a := by
      have := (all t).2.2.2 c d g
      omega
    subst e
    exact ⟨t,rfl,g.first (all t).1⟩
  have here : Contact (left^[n] a) (right^[n] b) (left^[n+1] a) (right^[n+1] b) :=
    ⟨all n,con⟩
  refine ⟨fun c d => ⟨list c d,?_⟩,fun x z => ⟨fun s => ?_,?_⟩⟩
  · rintro ⟨t,rfl,rfl⟩
    exact (all t).1
  · obtain ⟨c,d,w⟩ := s.contact A
    obtain ⟨t,e1,e2⟩ := list _ _ w.1.1
    have w1 := w.1
    rw [e1,e2] at w1
    have q := (w1.first (all t)).2.1
    have o := w.2
    rw [e2,q] at o
    have tn : t = n := by
      rcases Nat.lt_trichotomy t n with l | l | l
      · have := pos t l; omega
      · exact l
      · have := wide t l; omega
    subst tn
    have := s.start
    have := s.len
    omega
  · rintro ⟨rfl,rfl⟩
    exact here.short A

/-! Cut 5 with supply. -/

lemma no_window : ¬ Supply 4 6 := fun h => by
  obtain ⟨u,_,u4,_,_,p,_⟩ := sup_supply.parent A (by omega) (by omega) h
  have := P_mono u4
  rw [show P 4 = 6 by decide] at this
  omega

/-- (5,6] is never maximal: a deep later copy of site 6 ends a double. -/
lemma to_seven (h : Supply 5 6) : Supply 5 7 := by
  have no := no_window A
  rw [← hit_supply (by omega)] at no ⊢
  push Not at no
  obtain ⟨R,hR⟩ := no
  intro r
  obtain ⟨c,l,g⟩ := (hit_supply (by omega)).mpr h (max r R)
  have kc : k c = true := by
    have := g.letter (x := 5) le_rfl (by omega)
    simpa [show k 5 = true by decide] using this
  have kp : k (c-1) = true := by
    by_contra e
    refine hR ⟨c-1,by omega,(At.left g (by omega) (by omega) (by omega) ?_).weaken
      (Nat.le_max_right _ _)⟩
    rw [Bool.not_eq_true] at e
    rw [e]; decide
  have kn : k (c+1) = false := by
    have := no_222 (c-1)
    rw [show c-1+1 = c by omega,show c-1+2 = c+1 by omega] at this
    cases e : k (c+1) with
    | false => rfl
    | true => simp [kc,kp,e] at this
  exact ⟨c,l,(At.right g (by omega) (by rw [kn]; decide)).weaken (Nat.le_max_left _ _)⟩

omit A in
lemma lefts : left 4 = 5 ∧ left 5 = 6 ∧ left 6 = 8 ∧ right 4 = 7 ∧ right 5 = 8 ∧ right 6 = 10 ∧
    right 7 = 11 ∧ right 8 = 13 := by
  decide

lemma mx_four (h : Mx Supply 4 b) : b = 4 ∨ b = 5 := by
  have := h.2.1
  by_contra! l
  exact no_window A (supply_sub h.2.2.1 le_rfl (by omega) (by omega))

/-- The three seeds when cut 5 has supply. -/
theorem five (h : Supply 5 5) :
    (Mx Supply 5 5 ∧ Chain 5 5 7 9) ∨ (Mx Supply 5 7 ∧ Chain 4 4 5 8) ∨
      (Mx Supply 5 8 ∧ Chain 4 5 4 6) := by
  obtain ⟨l4,l5,l6,r4,r5,r6,r7,r8⟩ := lefts
  by_cases four : ∃ b, Mx Supply 4 b
  · obtain ⟨b,m⟩ := four
    have p := m.pad A sup_supply
    rcases mx_four A m with rfl | rfl
    · refine Or.inr (Or.inl ⟨by rwa [l4,r4] at p,?_⟩)
      have := single_chain A m (fun c d g => g.1) 1 (fun t ht => ?_) (fun t ht => ?_) ?_
      · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,l4,l5,r4] using this
      · refine ⟨m.iter A sup_supply t,m.iter A sup_supply (t+1),?_,fun c d g => ?_⟩ <;>
          (obtain rfl | rfl : t = 0 ∨ t = 1 := by omega) <;>
          simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l4,l5] <;> omega
      · obtain rfl : t = 0 := by omega
        simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l4]; omega
      · change left (left 4) = right 4 ∨ left (left 4)+1 = right 4; rw [l4,l5,r4]; decide
    · refine Or.inr (Or.inr ⟨by rwa [l4,r5] at p,?_⟩)
      have := single_chain A m (fun c d g => g.1) 0 (fun t ht => ?_) (fun t ht => by omega) ?_
      · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,l4] using this
      · obtain rfl : t = 0 := by omega
        refine ⟨m,p,?_,fun c d g => ?_⟩ <;>
          simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l4] <;> omega
      · change left 4 = 5 ∨ left 4+1 = 5; rw [l4]; decide
  · obtain ⟨c,d,c5,d5,m⟩ := cover A sup_supply (by omega) le_rfl h
    have c4 := m.1
    have : c ≠ 4 := by rintro rfl; exact four ⟨d,m⟩
    obtain rfl : c = 5 := by omega
    have parent {c d : ℕ} (w : c+2 ≤ d) (m : Mx Supply c d) : ∃ u, 5 ≤ u ∧ left u = c := by
      obtain ⟨u,v,g,e,_⟩ := m.parent A sup_supply w
      have := g.1
      have : u ≠ 4 := by rintro rfl; exact four ⟨v,g⟩
      exact ⟨u,by omega,e⟩
    have d6 : d < 7 := by
      by_contra! l
      obtain ⟨u,u5,e⟩ := parent (by omega) m
      have := left_grows (show 3 ≤ u by omega)
      omega
    have : d ≠ 6 := by
      rintro rfl
      have := m.2.2.2 5 7 (by omega) le_rfl (by omega) (to_seven A m.2.2.1)
      omega
    obtain rfl : d = 5 := by omega
    refine Or.inl ⟨m,?_⟩
    have p := m.pad A sup_supply
    have := single_chain A m (fun c d g => by
      have := g.1
      have : c ≠ 4 := by rintro rfl; exact four ⟨d,g⟩
      omega) 1 (fun t ht => ?_) (fun t ht => ?_) ?_
    · simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,l5,l6,r5] using this
    · refine ⟨m.iter A sup_supply t,m.iter A sup_supply (t+1),?_,fun c d g => ?_⟩
      · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
        all_goals simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l5,l6]; omega
      · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
        · simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l5]; omega
        · simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l5,l6]
          by_contra! l
          obtain rfl : c = 7 := by omega
          rw [l5,r5] at p
          have := p.lt g (by omega)
          obtain ⟨u,u5,e⟩ := parent (by omega) g
          rcases Nat.eq_or_lt_of_le u5 with q | q
          · subst q; omega
          · have := P_mono (show 6 ≤ u from q)
            unfold left at e l6; omega
    · obtain rfl : t = 0 := by omega
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,l5]; omega
    · change left (left 5) = right 5 ∨ left (left 5)+1 = right 5; rw [l5,l6,r5]; decide
end

/-- A maximal interval from cut 5 gives the greatest supplied end. -/
lemma Mx.greatest (h : Mx Supply 5 m) : IsGreatest {b | 5 ≤ b ∧ Supply 5 b} m := by
  refine ⟨⟨h.2.1,h.2.2.1⟩,fun b hb => ?_⟩
  by_contra! l
  have := h.2.2.2 5 b (by omega) le_rfl l.le hb.2
  omega

/-- The second table: m = max{b ≥ 5 : [5,b] has supply} is 5, 7 or 8. -/
theorem five_table (A : ¬ Supply 3 3) (h : Supply 5 5) :
    (IsGreatest {b | 5 ≤ b ∧ Supply 5 b} 5 ∧ Chain 5 5 7 9) ∨
    (IsGreatest {b | 5 ≤ b ∧ Supply 5 b} 7 ∧ Chain 4 4 5 8) ∨
    (IsGreatest {b | 5 ≤ b ∧ Supply 5 b} 8 ∧ Chain 4 5 4 6) := by
  rcases five A h with g | g | g
  · exact Or.inl ⟨g.1.greatest,g.2⟩
  · exact Or.inr (Or.inl ⟨g.1.greatest,g.2⟩)
  · exact Or.inr (Or.inr ⟨g.1.greatest,g.2⟩)

#print axioms five_table
end Kol.Pairs
