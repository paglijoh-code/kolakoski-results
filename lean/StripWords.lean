import StripLate
import LastSplit
import DefectThree

/-! ordinary-strip-tests: exact ordinary counts. -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs Kol.One
variable {a b c d p q u v w x y z r s t n m N L j i M h T a' b' c' d' : ℕ}

/-- A complete ordered list of the maximal supplied intervals from cut 4 on. -/
structure Enum (α β : ℕ → ℕ) : Prop where
  mono : StrictMono α
  mem : ∀ i, Mx Supply (α i) (β i)
  all : ∀ a b, Mx Supply a b → ∃ i, α i = a ∧ β i = b

section
variable (A : ¬ Supply 3 3)
include A

/-- The list exists. -/
theorem enum_exists (L : Listed) : ∃ α β, Enum α β := by
  classical
  obtain ⟨p,q,_,g,_⟩ := meeting_root A L
  have inf : (Set.ofPred fun a => ∃ b, Mx Supply a b).Infinite :=
    Set.infinite_of_forall_exists_gt fun n => ⟨left^[n+1] p,⟨_,g.iter A sup_supply (n+1)⟩,by
      have := left_iter_ge (show 3 ≤ p by have := g.1; omega) (n+1); omega⟩
  have ex (i : ℕ) : ∃ b, Mx Supply (Nat.nth (fun a => ∃ b, Mx Supply a b) i) b :=
    Nat.nth_mem_of_infinite inf i
  choose β hβ using ex
  refine ⟨_,β,Nat.nth_strictMono inf,hβ,fun a b h => ?_⟩
  have : a ∈ Set.range (Nat.nth fun a => ∃ b, Mx Supply a b) := by
    rw [Nat.range_nth_of_infinite inf]; exact ⟨b,h⟩
  obtain ⟨i,e⟩ := this
  refine ⟨i,e,?_⟩
  have g := hβ i
  rw [e] at g
  exact g.first h

omit A in
lemma flanks (x2 : 2 ≤ x) (xz : x ≤ z) (j : ℕ) : 2 ≤ left^[j] x ∧ left^[j] x ≤ right^[j] z ∧
    ∀ r, CopyLR r (left^[j] x) (right^[j] z) ↔ CopyLR (r+j) x z := by
  induction j with
  | zero => exact ⟨x2,xz,fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨?_,?_,fun r => ?_⟩
    · have := P_mono h1
      have : P 2 = 3 := by decide +kernel
      rw [left_eq]; omega
    · have := P_mono h2; rw [left_eq,right_eq]; omega
    · rw [(decode_flanks h1 h2 r).2.2.2,h3,show r+1+j = r+(j+1) by omega]

lemma child_iter (g : Contact a b a' b') (j : ℕ) :
    Nx Supply (left^[j] a) (right^[j] b) (left^[j] a') (right^[j] b') ∧
      left^[j] a' ≤ right^[j] b := by
  induction j with
  | zero => exact ⟨g.1,by have := g.2; change a' ≤ b; omega⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨child A ih.1 ih.2,?_⟩
    have := P_mono ih.2
    rw [left_eq,right_eq]; omega

/-- Late neighbours: the word just around their overlap has no later copy. -/
theorem late_block (L : Listed) : ∃ N, ∀ a b a' b', Nx Supply a b a' b' → N ≤ a →
    a' ≤ b ∧ ¬ Hit 0 (a'-1) (b+1) := by
  obtain ⟨fin,_,_,late⟩ := five_roots A L
  have ex (r : ℕ) : ∃ N, Root Supply r → ∀ j b a' b', Nx Supply (left^[j] r) b a' b' →
      N ≤ left^[j] r → a' ≤ b ∧ ¬ Hit 0 (a'-1) (b+1) := by
    by_cases R : Root Supply r
    swap
    · exact ⟨0,fun g => (R g).elim⟩
    obtain ⟨s,R,rs⟩ := R
    obtain ⟨t,c,d,g⟩ := orbit_contact A late R rs
    have g4 := g.1.2.1.1
    have gl := g.2
    have sh := (g.short A).bad
    rw [← hit_supply (by omega)] at sh
    push Not at sh
    obtain ⟨r0,sh⟩ := sh
    refine ⟨left^[t+r0] r,fun _ j b a' b' q l => ?_⟩
    have r4 := R.1
    have tj : t+r0 ≤ j := by
      by_contra! o
      have := left_iter_ge (show 3 ≤ left^[j] r by
        have := left_iter_ge (show 3 ≤ r by omega) j; omega) (t+r0-j)
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel o.le] at this
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
    have w := child_iter A g n
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm n t] at w
    have e1 := q.1.first w.1.1
    subst e1
    have e2 : a' = left^[n] c := (q.first w.1).2.1
    subst e2
    refine ⟨w.2,fun hh => sh ?_⟩
    have fl := flanks (show 2 ≤ c by omega) (show c ≤ right^[t] s by omega) n
    rw [← Function.iterate_add_apply,Nat.add_comm n t] at fl
    have hh := (fl.2.2 0).mp ((copyLR_iff (by omega) fl.2.1).mpr hh)
    exact ((copyLR_iff (by omega) (by omega)).mp hh).weaken (by omega)
  choose f hf using ex
  obtain ⟨B,hB⟩ := (fin.image f).bddAbove
  refine ⟨B,fun a b a' b' g l => ?_⟩
  obtain ⟨j,p,q,R,pq,rfl,rfl⟩ := from_root A a b g.1
  exact hf p ⟨q,R,pq⟩ j _ _ _ g ((hB ⟨p,⟨q,R,pq⟩,rfl⟩).trans l)

omit A in
lemma enum_next {α β : ℕ → ℕ} (E : Enum α β) (i : ℕ) :
    Nx Supply (α i) (β i) (α (i+1)) (β (i+1)) := by
  refine ⟨E.mem i,E.mem (i+1),E.mono (Nat.lt_succ_self i),fun c d g => ?_⟩
  obtain ⟨j,rfl,_⟩ := E.all c d g
  rcases Nat.lt_or_ge i j with l | l
  · exact Or.inr (E.mono.monotone l)
  · exact Or.inl (E.mono.monotone l)

omit A in
lemma enum_cell {α β : ℕ → ℕ} (E : Enum α β) (l : α j ≤ x) :
    ∃ i ≥ j, α i ≤ x ∧ x < α (i+1) := by
  classical
  have ex : ∃ i, x < α (i+1) := ⟨x,by have := E.mono.le_apply (x := x+1); omega⟩
  have h1 := Nat.find_spec ex
  have h2 := fun m => Nat.find_min ex (m := m)
  generalize Nat.find ex = i at *
  have ij : j ≤ i := by
    by_contra! o
    have := E.mono.monotone (show i+1 ≤ j by omega); omega
  refine ⟨i,ij,?_,h1⟩
  rcases ij.eq_or_lt with e | e
  · rwa [← e]
  · have := h2 (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega

/-- For long words the last starts are the early cuts and the cuts whose word leaves the
maximal interval. -/
theorem last_starts (L : Listed) {α β : ℕ → ℕ} (E : Enum α β) : ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀,
    (∀ x < α j, ¬ Hit 0 x (x+n)) ∧
    ∀ i ≥ j, ∀ x, α i ≤ x → x < α (i+1) → (¬ Hit 0 x (x+n) ↔ β i < x+n) := by
  obtain ⟨N,hN⟩ := late_block A L
  refine ⟨N,fun j hj => ?_⟩
  obtain ⟨B,hB⟩ := bounded_upto A (α j)
  refine ⟨B,fun n hn => ⟨fun x hx => hB x hx n hn,fun i hi x l u => ⟨fun no => ?_,fun o hh => ?_⟩⟩⟩
  · by_contra! o
    have m := E.mem i
    exact no ((hit_supply (by omega)).mpr (supply_sub m.2.2.1 l (by omega) o) 0)
  · have := E.mono.le_apply (x := i)
    have g := hN _ _ _ _ (enum_next E i) (by omega)
    exact g.2 (hh.sub (by omega) (by omega) (by omega))

/-- Long words at any cut either recur arbitrarily late or have no later copy. -/
theorem dichotomy (L : Listed) : ∃ n₀, ∀ n ≥ n₀, ∀ x, Strong x (x+n) ∨ ¬ Hit 0 x (x+n) := by
  obtain ⟨α,β,E⟩ := enum_exists A L
  obtain ⟨i₀,h⟩ := last_starts A L E
  obtain ⟨n₀,h⟩ := h i₀ le_rfl
  refine ⟨n₀,fun n hn x => ?_⟩
  obtain ⟨h1,h2⟩ := h n hn
  by_cases l : α i₀ ≤ x
  · obtain ⟨i,hi,l,u⟩ := enum_cell E l
    by_cases o : β i < x+n
    · exact Or.inr ((h2 i hi x l u).mpr o)
    · have m := E.mem i
      have := m.1
      exact Or.inl (supply_strong A L (by omega) (by omega)
        (supply_sub m.2.2.1 l (by omega) (by omega)))
  · exact Or.inr (h1 x (by omega))

omit A in
/-- The step from late copies to words that occur twice. -/
theorem twice_of (di : ∃ n₀, ∀ n ≥ n₀, ∀ x, Strong x (x+n) ∨ ¬ Hit 0 x (x+n)) : ∃ n₀, ∀ n ≥ n₀, ∀ x y, x ≠ y → seg x (x+n) = seg y (y+n) →
    ∀ M, ∃ z ≥ M, seg z (z+n) = seg x (x+n) := by
  obtain ⟨n₀,h⟩ := di
  have key (n x y M : ℕ) (hn : n₀ ≤ n) (l : x < y) (e : seg x (x+n) = seg y (y+n)) :
      ∃ z ≥ M, seg z (z+n) = seg x (x+n) := by
    have g := (h n hn x).resolve_right fun no => no (hit_word.mpr ⟨y,l,e.symm⟩)
    obtain ⟨z,hz,g⟩ := (far_strong (by omega)).mpr g 0 M
    have := g.word
    rw [Nat.add_sub_cancel_left] at this
    exact ⟨z,hz,this⟩
  refine ⟨n₀,fun n hn x y ne e M => ?_⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact key n x y M hn l e
  · rw [e]; exact key n y x M hn l e.symm

/-- Every long word that occurs twice occurs arbitrarily late. -/
theorem twice (L : Listed) : ∃ n₀, ∀ n ≥ n₀, ∀ x y, x ≠ y → seg x (x+n) = seg y (y+n) →
    ∀ M, ∃ z ≥ M, seg z (z+n) = seg x (x+n) := twice_of (dichotomy A L)

omit A in
/-- The step to equal counts. -/
theorem agree_of (di : ∃ n₀, ∀ n ≥ n₀, ∀ x, Strong x (x+n) ∨ ¬ Hit 0 x (x+n)) :
    ∃ n₀, ∀ n ≥ n₀, Pairs.F n = U n := by
  obtain ⟨n₀,h⟩ := twice_of di
  refine ⟨n₀,fun n hn => ?_⟩
  have uniq (x y : ℕ) (hx : LastStart n x) (e : seg y (y+n) = seg x (x+n)) : y = x := by
    by_contra ne
    obtain ⟨z,hz,g⟩ := h n hn x y (Ne.symm ne) e.symm (x+1)
    exact hx (hit_word.mpr ⟨z,by omega,g⟩)
  rw [← last_card n]
  unfold U
  have : OneWords n = (fun x => seg x (x+n)) '' {x | LastStart n x} := by
    ext w
    constructor
    · rintro ⟨x,hx,g⟩
      refine ⟨x,fun hh => ?_,hx⟩
      obtain ⟨y,l,e⟩ := hit_word.mp hh
      have := g y (e.trans hx); omega
    · rintro ⟨x,hx,e⟩
      exact ⟨x,e,fun y hy => uniq x y hx (hy.trans e.symm)⟩
  rw [this,Set.InjOn.ncard_image fun x _ y hy e => uniq y x hy e]

/-- For long words, finitely often means exactly once. -/
theorem counts_agree (L : Listed) : ∃ n₀, ∀ n ≥ n₀, Pairs.F n = U n := agree_of (dichotomy A L)

/-- The last starts, described by two endpoint lists. -/
def Starts (α β : ℕ → ℕ) := ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀,
    (∀ x < α j, ¬ Hit 0 x (x+n)) ∧
    ∀ i ≥ j, ∀ x, α i ≤ x → x < α (i+1) → (¬ Hit 0 x (x+n) ↔ β i < x+n)

omit A in
/-- The count of words that occur finitely often, from endpoint lists. -/
theorem count_of {α β : ℕ → ℕ} (mo : StrictMono α) (st : Starts α β)
    (ag : ∃ n₀, ∀ n ≥ n₀, Pairs.F n = U n) : ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀,
    Pairs.F n = U n ∧ ∃ M, ∀ m ≥ M, Pairs.F n = α j+∑ i ∈ Finset.Ico j m,
      min (α (i+1)-α i) (α (i+1)+n-1-β i) := by
  classical
  obtain ⟨i₀,h⟩ := st
  obtain ⟨n₁,hu⟩ := ag
  refine ⟨i₀,fun j hj => ?_⟩
  obtain ⟨n₀,h⟩ := h j hj
  refine ⟨n₀+n₁+1,fun n hn => ⟨hu n (by omega),?_⟩⟩
  obtain ⟨h1,h2⟩ := h n (by omega)
  obtain ⟨B,hB⟩ := (last_finite n).bddAbove
  refine ⟨B+j+1,fun m hm => ?_⟩
  have key : ∀ m ≥ j, ((Finset.range (α m)).filter fun x => LastStart n x).card =
      α j+∑ i ∈ Finset.Ico j m,min (α (i+1)-α i) (α (i+1)+n-1-β i) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have all : ∀ x ∈ Finset.range (α j), LastStart n x := fun x hx =>
        h1 x (Finset.mem_range.mp hx)
      rw [Finset.Ico_self,Finset.sum_empty,Finset.filter_true_of_mem all,Finset.card_range,Nat.add_zero]
    | succ m hm ih =>
      have mm : α m < α (m+1) := mo (Nat.lt_succ_self m)
      have : (Finset.range (α (m+1))).filter (fun x => LastStart n x) =
          (Finset.range (α m)).filter (fun x => LastStart n x) ∪
            Finset.Ico (max (α m) (β m+1-n)) (α (m+1)) := by
        ext x
        rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter,Finset.mem_range,
          Finset.mem_range,Finset.mem_Ico]
        by_cases l : α m ≤ x
        · by_cases u : x < α (m+1)
          · have e : LastStart n x ↔ β m < x+n := h2 m hm x l u
            rw [e]; omega
          · exact ⟨fun g => (u g.1).elim,fun g => by rcases g with g | g <;> omega⟩
        · have l1 : x < α m := by omega
          exact ⟨fun g => Or.inl ⟨l1,g.2⟩,fun g => by
            rcases g with g | g
            · exact ⟨by omega,g.2⟩
            · omega⟩
      rw [this,Finset.card_union_of_disjoint,ih,Finset.sum_Ico_succ_top hm,Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro x hx g
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        have := (Finset.mem_Ico.mp g).1
        omega
  rw [← key m (by omega),← last_card n,← Set.ncard_coe_finset]
  congr 1
  ext x
  rw [Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
  refine ⟨fun hx => ⟨?_,hx⟩,fun hx => hx.2⟩
  have := hB hx
  have := mo.le_apply (x := m)
  omega

/-- The exact count of words that occur finitely often, for all long lengths. Terms beyond the
bound M vanish. -/
theorem exact_count (L : Listed) {α β : ℕ → ℕ} (E : Enum α β) : ∃ i₀, ∀ j ≥ i₀, ∃ n₀, ∀ n ≥ n₀,
    Pairs.F n = U n ∧ ∃ M, ∀ m ≥ M, Pairs.F n = α j+∑ i ∈ Finset.Ico j m,
      min (α (i+1)-α i) (α (i+1)+n-1-β i) :=
  count_of E.mono (last_starts A L E) (counts_agree A L)

end

#print axioms late_block
#print axioms twice
#print axioms exact_count
end Kol.StripTest
