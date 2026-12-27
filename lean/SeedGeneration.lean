import SeedTargets

/-! Actual prefix generations and the four equivalent return criteria. -/
namespace Kol.Seeds
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.RO Kol.FC Kol.Dek

def Reach : ℕ → ℕ → Word → Prop
  | 0,n,w => w = phs n 9
  | j+1,n,w => ∃ v, Reach j (n+1) v ∧ w ∈ children n v

lemma parent_in {a b x : ℕ} (_ha : 3 ≤ a) (ab : a ≤ b)
    (lo : left a ≤ x) (hi : x ≤ right b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ (x = P y ∨ x = P y-1 ∨ x = P y+1) := by
  unfold left at lo
  unfold right at hi
  by_cases l : x ≤ P a
  · exact ⟨a,le_rfl,ab,by omega⟩
  by_cases r : P b ≤ x
  · exact ⟨b,ab,le_rfl,by omega⟩
  have fs := first_spec (x-1)
  have fl := first_le (x-1)
  have := le_P a
  exact ⟨first (x-1), P_le_iff.mp (by omega), P_le_iff.mp (by omega),by omega⟩

theorem generation (j n : ℕ) (w : Word) :
    Reach j n w ↔ ∃ x, left^[j] 9 ≤ x ∧ x ≤ right^[j] 9 ∧ w = phs n x := by
  induction j generalizing n w with
  | zero =>
    simp only [Reach,Function.iterate_zero_apply]
    exact ⟨fun h => ⟨9,le_rfl,le_rfl,h⟩,by
      rintro ⟨x,l,r,h⟩; rwa [show x = 9 by omega] at h⟩
  | succ j ih =>
    rw [Reach,Function.iterate_succ_apply',Function.iterate_succ_apply']
    have big := grows (by decide : 3 ≤ 9) j
    constructor
    · rintro ⟨v,h,c⟩
      obtain ⟨y,l,r,rfl⟩ := (ih _ _).mp h
      rw [actual y _ (by omega)] at c
      have low := lm l
      have high := rm r
      unfold left at low
      unfold right at high
      unfold left right
      simp only [List.mem_cons,List.not_mem_nil,or_false] at c
      rcases c with e|e|e
      · exact ⟨P y,by omega,by omega,e⟩
      · exact ⟨P y-1,by omega,by omega,e⟩
      · exact ⟨P y+1,by omega,by omega,e⟩
    · rintro ⟨x,l,r,rfl⟩
      obtain ⟨y,a,b,c⟩ := parent_in (by omega) (iter_order le_rfl j) l r
      refine ⟨phs (n+1) y,(ih _ _).mpr ⟨y,a,b,rfl⟩,?_⟩
      rw [actual y _ (by omega)]
      rcases c with rfl|rfl|rfl <;> simp

def Two := ∀ n, ∃ j w, 0 < j ∧ Reach j n w ∧ w ∈ targets n true
def Three := ∀ n M, ∃ j w, M ≤ j ∧ Reach j n w ∧ w ∈ targets n false

theorem two_four (h : Two) : AnySeed Cofinal := by
  apply signed
  intro n
  obtain ⟨j,w,hj,hg,ht⟩ := h n
  obtain ⟨x,l,_,rfl⟩ := (generation _ _ _).mp hg
  cases j with
  | zero => omega
  | succ j =>
    rw [Function.iterate_succ_apply] at l
    have eq : left 9 = 13 := small.1
    rw [eq] at l
    have := grows (by decide : 3 ≤ 13) j
    exact ⟨x,by omega,ht⟩

lemma prepended {x n : ℕ} (h : phs n (P x) = phs n 11) :
    phs (n+1) x ∈ targets (n+1) false := by
  rw [phs_succ,h]
  cases x.bodd <;> simp [targets]

lemma parent_target {n y N : ℕ} (hy : P (N+1) ≤ y)
    (h : phs n y = phs n 11) (two : k (y-1) = true ∨ k y = true) :
    ∃ x, N ≤ x ∧ phs (n+1) x ∈ targets (n+1) false := by
  have pos := le_P (N+1)
  let x := first (y-1)
  have lo : y-1 < P x := first_spec _
  have hi : P x ≤ y-1+2 := first_le _
  have nx : N+1 ≤ x := P_le_iff.mp (by omega)
  refine ⟨x,by omega,?_⟩
  by_cases eq : P x = y
  · apply prepended; rwa [eq]
  have nb : ¬bd y := by
    rintro ⟨c,hc⟩
    have f : x ≤ c := first_min (by omega)
    have := P_mono f
    omega
  have matchK : k (y-1) = k y := not_ne_iff.mp (fun e => nb ((bd_iff (by omega)).mpr e))
  have ky : k y = true := two.elim (fun e => matchK.symm.trans e) id
  have px : P x = y+1 := by omega
  have even : x.bodd = false := by
    have hk := SQ.k_pred_P (show 1 ≤ x by omega)
    rw [px,Nat.add_sub_cancel,ky] at hk
    cases z : x.bodd
    · rfl
    · rw [z] at hk; contradiction
  have e := (phs_step_iff (m := n) (ky.trans small.2.2.2.symm)).mpr h
  have hm : phs (n+1) x = phs (n+1) 8 := by
    rw [phs_succ,phs_succ,even,px,small.2.1,e]; rfl
  simp [targets,hm]

lemma late_targets (h : AnySeed Cofinal) (n N : ℕ) :
    ∃ x, N ≤ x ∧ phs n x ∈ targets n false := by
  cases n with
  | zero => exact ⟨N,le_rfl,by simp [targets,phs]⟩
  | succ n =>
    rcases h with h|h|h
    · obtain ⟨d,p,l⟩ := h (n+1) N
      exact ⟨9+d,l,by rw [← p.bits]; simp [targets]⟩
    · obtain ⟨d,p,l⟩ := h n (P (N+1))
      have hk := p.letter (x := 10) le_rfl (by decide)
      have e := (phs_step_iff hk).mpr p.bits
      apply parent_target (y := 10+d+1) (by omega) e.symm
      exact Or.inl (by rw [Nat.add_sub_cancel,← hk,small.2.2.1])
    · obtain ⟨d,p,l⟩ := h n (P (N+1))
      have hk := p.letter (x := 11) le_rfl (by decide)
      exact parent_target l p.bits.symm (Or.inr (hk.symm.trans small.2.2.2))

theorem four_three (h : AnySeed Cofinal) : Three := by
  intro n M
  obtain ⟨x,hx,t⟩ := late_targets h n (max (left^[12] 9) (right^[M] 9 + 1))
  have overlap : left^[12+1] 9 + 0 ≤ right^[12] (9+0) := by
    obtain ⟨l,r,e,o,_⟩ := contacts.2.1
    change left^[12] 9 = 994 at l
    change right^[12] 9 = 1490 at r
    rw [Function.iterate_succ_apply',l,Nat.add_zero 9,r]
    change left 994 = 1488 at e
    rw [e]; exact o
  obtain ⟨i,_,l,u⟩ := cover (by decide) (by decide) overlap (show left^[12] 9 ≤ x by omega)
  change x ≤ right^[i] 9 at u
  have mono : Monotone (fun i => right^[i] 9) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (le_P _).trans (Nat.le_succ _)
  have mi : M ≤ i := by
    by_contra! lt
    have z : right^[i] 9 ≤ right^[M] 9 := mono lt.le
    omega
  exact ⟨i,_,mi,(generation _ _ _).mpr ⟨x,l,u,rfl⟩,t⟩

theorem three_two (h : Three) : Two := by
  intro n
  obtain ⟨j,w,hj,g,t⟩ := h n 1
  exact ⟨j,w,hj,g,List.mem_append_left _ t⟩

theorem four_tests : (AnySeed (Repeats false) ↔ Two) ∧ (Two ↔ Three) ∧ (Three ↔ AnySeed Cofinal) :=
  ⟨one_iff_four.trans ⟨fun h => three_two (four_three h),two_four⟩,
    ⟨fun h => four_three (two_four h),three_two⟩,⟨fun h => two_four (three_two h),four_three⟩⟩

#print axioms generation
#print axioms four_tests
end Kol.Seeds
