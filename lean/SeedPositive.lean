import SeedExact

/-! Exact target hits and arbitrarily late exact copies. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.FirstStart Kol.ReturnPads Kol.Dek Kol.RO Kol.FC
open scoped Classical
variable {x y j N : ℕ} {s : Bool}

lemma exact_eight (h : OftenExact 8 0) : OftenExact 11 1 := by
  intro N
  obtain ⟨u,lo,p⟩ := h (N+14)
  have q : Full false (left 8) (right 8) (left u) (right u) :=
    fun n => (p (n+1)).pad (by decide) le_rfl (by omega) le_rfl
  have l : left 8 = 11 := by rw [left,small.2.1]
  have r : right 8 = 13 := by rw [right,small.2.1]
  rw [l,r] at q
  have := le_P u
  have low : N ≤ left u := by unfold left; omega
  obtain ⟨c,d,k,o,_,f⟩ := q.inner (by unfold left right; omega) le_rfl
    (show 11 ≤ 12 by decide) (by decide)
  have len := f.width
  exact ⟨c,by omega,by rw [show c+1 = d by omega]; exact f⟩

lemma exact_direct (hx : 13 ≤ x) {f : Stream} (hf : f ∈ direct)
    (eq : ∀ i, phs i x = if s then flip (f i) else f i) : AnySeed OftenExact := by
  simp only [direct,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl|rfl|hf
  · have p : Full s 9 9 x x := by
      intro n
      exact ⟨by simp [seg_self,orient],by simpa using eq n⟩
    exact Or.inl (exact_nest p (by omega) contacts.2.1 (by decide) (by decide) (by decide))
  · have p : Full s 8 8 x x := by
      intro n
      exact ⟨by simp [seg_self,orient],by simpa using eq n⟩
    exact Or.inr (Or.inr (exact_eight
      (exact_nest p (by omega) contacts.1 (by decide) (by decide) (by decide))))
  have tail (n : ℕ) : phs n (P x) = if s then flip (phs n 11) else phs n 11 := by
    have e := eq (n+1)
    rcases hf with rfl|rfl <;> cases s <;> rw [phs_succ] at e <;> exact (List.cons.inj e).2
  have := le_P x
  right
  cases b : x.bodd
  · have k2 : k (P x-1) = true := by rw [SQ.k_pred_P (by omega),b]; rfl
    cases s
    · left
      have hk := k2.trans small.2.2.1.symm
      have p : Full false 10 (10+1) (P x-1) (P x-1+1) := by
        intro n
        refine ⟨by rw [seg_single,seg_single,hk]; rfl,?_⟩
        apply (phs_step_iff hk).mp
        rw [Nat.sub_add_cancel (by omega)]
        exact tail n
      exact exact_nest p (by omega) contacts.2.2.1 (by decide) (by decide) (by decide)
    · right
      have p : Full true 11 (11+1) (P x-1) (P x-1+1) := by
        intro n
        refine ⟨by rw [seg_single,seg_single,k2,small.2.2.2]; rfl,?_⟩
        change phs n (P x-1+1) = flip (phs n 11)
        rw [Nat.sub_add_cancel (by omega)]
        exact tail n
      exact exact_nest p (by omega) contacts.2.2.2 (by decide) (by decide) (by decide)
  · have k2 := (k_P x).trans b
    cases s
    · right
      have p : Full false 11 (11+1) (P x) (P x+1) :=
        fun n => ⟨by rw [seg_single,seg_single,k2,small.2.2.2]; rfl,tail n⟩
      exact exact_nest p (by omega) contacts.2.2.2 (by decide) (by decide) (by decide)
    · left
      have hk := k2.trans small.2.2.1.symm
      have p : Full true 10 (10+1) (P x) (P x+1) :=
        fun n => ⟨by rw [seg_single,seg_single,hk]; rfl,(reflect_step hk.symm).mpr (tail n)⟩
      exact exact_nest p (by omega) contacts.2.2.1 (by decide) (by decide) (by decide)

theorem from_depth (h : Depth j) : AnySeed OftenExact := by
  obtain ⟨jp,x,hx,f,hf,eq⟩ := h
  have l := (Finset.mem_Icc.mp hx).1
  have big : 13 ≤ x := by
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply,show left 9 = 13 from small.1] at l
      have := grows (by decide : 3 ≤ 13) j
      omega
  rcases Finset.mem_union.mp hf with a|a
  · exact exact_direct (s := false) big a eq
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp a
  exact exact_direct (s := true) big hq eq

lemma from_parent (hy : P (N+1) ≤ y) (h : ∀ n, phs n y = phs n 11)
    (two : k (y-1) = true ∨ k y = true) : ∃ x, N ≤ x ∧ Exact x := by
  have pos := le_P (N+1)
  let x := first (y-1)
  have lo : y-1 < P x := first_spec _
  have hi : P x ≤ y-1+2 := first_le _
  have nx : N+1 ≤ x := P_le_iff.mp (by omega)
  refine ⟨x,by omega,?_⟩
  by_cases eq : P x = y
  · refine ⟨prep x.bodd,Finset.mem_union_left _ (by cases x.bodd <;> simp [direct]),?_⟩
    intro i
    cases i with
    | zero => simp [prep,phs]
    | succ i => rw [phs_succ,eq,h i,prep]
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
  refine ⟨fun n => phs n 8,Finset.mem_union_left _ (by simp [direct]),?_⟩
  intro i
  cases i with
  | zero => simp [phs]
  | succ i =>
    have e := (phs_step_iff (ky.trans small.2.2.2.symm)).mpr (h i)
    change phs (i+1) x = phs (i+1) 8
    rw [phs_succ,phs_succ,even,px,small.2.1,e]; rfl

lemma seed_hits (h : AnySeed OftenExact) (N : ℕ) : ∃ x, N ≤ x ∧ Exact x := by
  rcases h with h|h|h
  · obtain ⟨u,l,p⟩ := h N
    exact ⟨u,l,fun i => phs i 9,Finset.mem_union_left _ (by simp [direct]),fun i => (p i).hist⟩
  · obtain ⟨u,l,p⟩ := h (P (N+1))
    have hk : k u = k 10 := by
      have w : seg u (u+1) = seg 10 (10+1) := (p 0).word
      simpa [seg_single] using w
    apply from_parent (y := u+1) (by omega) (fun i => (phs_step_iff hk).mpr (p i).hist)
    exact Or.inl (by rw [Nat.add_sub_cancel,hk,small.2.2.1])
  · obtain ⟨u,l,p⟩ := h (P (N+1))
    apply from_parent l (fun i => (p i).hist)
    have w : seg u (u+1) = seg 11 (11+1) := (p 0).word
    exact Or.inr (by simpa [seg_single,small.2.2.2] using w)

theorem to_depth (h : AnySeed OftenExact) : ∃ j, Depth j := by
  obtain ⟨x,hx,t⟩ := seed_hits h (left^[12] 9)
  have ov : left^[12+1] 9 + 0 ≤ right^[12] (9+0) := by
    obtain ⟨l,r,e,o,_⟩ := contacts.2.1
    change left^[12] 9 = 994 at l
    change right^[12] 9 = 1490 at r
    rw [Function.iterate_succ_apply',l,Nat.add_zero 9,r]
    change left 994 = 1488 at e
    rw [e]; exact o
  obtain ⟨i,k,l,r⟩ := cover (by decide) (by decide) ov hx
  exact ⟨i,by omega,x,Finset.mem_Icc.mpr ⟨l,r⟩,t⟩

theorem exact_test : 0 < Filter.limsup fraction Filter.atTop ↔ AnySeed OftenExact :=
  positive_iff.trans (fixed_path.symm.trans ⟨by rintro ⟨j,d⟩; exact from_depth d,to_depth⟩)

#print axioms exact_test
end Kol.Seeds
