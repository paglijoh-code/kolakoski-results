import FinCrit

/-! finitely-many-subsystems: Lemma 2.2, Proposition 1(b) and Corollary 7(a) without its statement
on the complexity exponent. The word "morphic" is replaced by the parity lock (II). -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function
variable {A B Y Z : Set (ℤ → Bool)} {m n s e : ℕ}

lemma meet_congr (a : A = Y) (b : B = Z) (h : Meet n A B) : Meet n Y Z := a ▸ b ▸ h

lemma flip_congr (a : A = B) (h : flip A = A) : flip B = B := a ▸ h

lemma sym_of_flip (h : flip A = A) : DZ.Sym A := fun x hx => by
  rw [← h] at hx; exact hx

/-- An omitted smooth word bounds the ranks of the factors. -/
lemma bounded_rank (h : FC.Yh ≠ Xs) : ∃ s, ∀ V, Tgt.IsFactor V → ¬ InB s V := by
  by_contra! H
  refine h (Yh_sub_Xs.antisymm fun x hx => mem_Yh_iff.2 fun a n => ?_)
  exact dekking_of_rank H _ (mem_Lg_Xs.1 (wd_mem_Lg hx a n))

/-- There are no two consecutive free steps. -/
theorem no_two (h : FC.Yh ≠ Xs) (A : Ms FC.Yh) (a : flip A.1 = A.1)
    (b : flip (der (dc_base BY) A).1 = (der (dc_base BY) A).1) : False := by
  let Y : Sh BY := ⟨A.1,A.2.2.ne,A.2.2.closed,A.2.2.inv,A.2.1⟩
  exact no_two_free (Y := Y) A.2.2.directed (sym_of_flip a) (sym_of_flip b)
    (finRank_BY (bounded_rank h) _)

/-- Two consecutive steps are locked: [OM, Lemma 4.4(b)] for distance 1. -/
theorem two_locked (h : FC.Yh ≠ Xs) (A : Ms FC.Yh) :
    ∃ i, flip ((der (dc_base BY))^[i] A).1 ≠ ((der (dc_base BY))^[i] A).1 ∧
      flip ((der (dc_base BY))^[i+1] A).1 ≠ ((der (dc_base BY))^[i+1] A).1 := by
  by_contra! H
  set D := der (dc_base BY)
  have inv (i : ℕ) := (D^[i] A).2.2.inv
  have all (n : ℕ) : ∀ i, Meet n (D^[i] A).1 (D^[i+1] A).1 := by
    induction n with
    | zero =>
      intro i
      obtain ⟨w,hw,l⟩ := some_word (D^[i] A).2.2.ne 0
      obtain ⟨v,hv,k⟩ := some_word (D^[i+1] A).2.2.ne 0
      rw [List.length_eq_zero_iff] at l k
      subst l; subst k
      exact ⟨[],hw,hv,le_rfl⟩
    | succ n ih =>
      intro i
      have k := meet_congr (congrArg Subtype.val (iterate_succ_apply' D i A))
        (congrArg Subtype.val (iterate_succ_apply' D (i+1) A)) (ih (i+1))
      by_cases q : flip (D^[i] A).1 = (D^[i] A).1
      · exact lift_step (m := n) (dc_base BY) (D^[i] A).2.1 (D^[i+1] A).2.1 (inv i) (inv (i+1))
          (Or.inl q) le_rfl k
      · obtain ⟨w,a,b,c⟩ := k
        obtain ⟨w,a,b,c⟩ := lift_step (m := n) (dc_base BY) (D^[i+1] A).2.1 (D^[i] A).2.1
          (inv (i+1)) (inv i) (Or.inl (H i q)) le_rfl ⟨w,b,a,c⟩
        exact ⟨w,b,a,c⟩
  have e : A = D A := Subtype.ext (eq_of_meet A.2.2 (D A).2.2 fun n => ⟨n,le_rfl,all n 0⟩)
  have s : flip A.1 = A.1 := by
    by_contra q
    have := H 0 q
    change flip (D A).1 = (D A).1 at this
    rw [← e] at this
    exact q this
  exact no_two h A s (by change flip (D A).1 = (D A).1; rw [← e]; exact s)

/-- The number of free steps in p consecutive steps. -/
noncomputable def free (A : Ms FC.Yh) (p : ℕ) : ℕ := by
  classical exact ((Finset.range p).filter fun i =>
    flip ((der (dc_base BY))^[i] A).1 = ((der (dc_base BY))^[i] A).1).card

/-- Lemma 2.2, for one cycle: if K omits a smooth word, a cycle of length p has f < p/2 free steps.
Finiteness is not used. -/
theorem lemma_two_two (h : FC.Yh ≠ Xs) (A : Ms FC.Yh) (p0 : 0 < n)
    (p : IsPeriodicPt (der (dc_base BY)) n A) : 2*free A n < n := by
  classical
  set D := der (dc_base BY) with hD
  have red (i : ℕ) : D^[i%n] A = D^[i] A := p.iterate_mod_apply i
  let F := (Finset.range n).filter fun i => flip (D^[i] A).1 = (D^[i] A).1
  obtain ⟨j,j0,j1⟩ := two_locked h A
  let g : ℕ → ℕ := fun i => (i+1)%n
  have sub : insert ((j+1)%n) (F.image g) ⊆ Finset.range n \ F := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ p0),fun k => j1 ?_⟩
      have := (Finset.mem_filter.1 k).2
      rwa [red] at this
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ p0),fun k => ?_⟩
      have a := (Finset.mem_filter.1 k).2
      change flip (D^[(i+1)%n] A).1 = (D^[(i+1)%n] A).1 at a
      rw [red] at a
      exact no_two h _ (Finset.mem_filter.1 hi).2
        (flip_congr (congrArg Subtype.val (iterate_succ_apply' D i A)) a)
  have inj : Set.InjOn g F := fun a ha b hb e => by
    have ha := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    have : (a+1) ≡ (b+1) [MOD n] := e
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 this) ha hb
  have new : (j+1)%n ∉ F.image g := by
    intro k
    obtain ⟨i,hi,e⟩ := Finset.mem_image.1 k
    have : (i+1) ≡ (j+1) [MOD n] := e
    have := Nat.ModEq.add_right_cancel' 1 this
    refine j0 ?_
    rw [← red j,← this,Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)]
    exact (Finset.mem_filter.1 hi).2
  have sF : F ⊆ Finset.range n := Finset.filter_subset _ _
  have c := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem new,Finset.card_image_of_injOn inj,
    Finset.card_sdiff_of_subset sF,Finset.card_range] at c
  have : free A n = F.card := by unfold free; rfl
  omega

/-- A free member in the cycle gives p ≥ 3 and a locked step, so the cycle is mixed. -/
theorem mixed (h : FC.Yh ≠ Xs) (A : Ms FC.Yh) (s : flip A.1 = A.1) (p0 : 0 < n)
    (p : IsPeriodicPt (der (dc_base BY)) n A) :
    3 ≤ n ∧ 1 ≤ free A n ∧ 2*free A n < n := by
  classical
  have a := lemma_two_two h A p0 p
  have b : 1 ≤ free A n := by
    unfold free
    exact Finset.card_pos.2 ⟨0,Finset.mem_filter.2 ⟨Finset.mem_range.2 p0,s⟩⟩
  exact ⟨by omega,b,a⟩

open FC in
/-- A framed expansion in the hull is read from a cut whose parity is its colour. -/
lemma parity_Fr {c : Bool} {v : List Bool} (g : Fr c v ∈ Lg FC.Yh) :
    ∃ q, seg q (q + v.length) = v ∧ q.bodd = c := by
  obtain ⟨p,h⟩ := Lg_Yh g
  have hFl : 1 ≤ (Fx c v).length := by simp [Fx]
  have hl : (Fr c v).length = (Fx c v).length + 1 := by simp [Fr]
  rw [hl, seg_cons (by omega), Fr, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨t, ht⟩ := Fx_head c v
  have h3 : k (p + 1) = c := by
    rw [seg_cons (by omega), ht] at h2; exact (List.cons.inj h2).1
  obtain ⟨q, hq⟩ := (RO.bd_iff (t := p + 1) (by omega)).2 (by
    rw [Nat.add_sub_cancel, h1, h3]; cases c <;> decide)
  have hqc : q.bodd = c := by rw [← h3, ← hq, k_P]
  refine ⟨q, ?_, hqc⟩
  have e : Fx c (seg q (q + v.length)) = seg (P q) (P (q + v.length) + 1) := by
    rw [seg_snoc (P_mono (by omega)), Fx, ← hqc, E_seg (by omega), k_P, length_seg,
      Nat.add_sub_cancel_left, Nat.bodd_add]
  set N := max (P (q + v.length) + 1) (p + ((Fx c v).length + 1))
  refine Fx_unique (c := c) (L := seg (P q) N) (by simp [length_seg]) ?_ ?_
  · rw [e, ← seg_append (b := P (q + v.length) + 1)
      ((P_mono (by omega : q ≤ q + v.length)).trans (Nat.le_succ _)) (le_max_left _ _)]
    exact prefix_append _ _
  · rw [hq, ← seg_append (b := p + ((Fx c v).length + 1)) (by omega) (le_max_right _ _), h2]
    exact prefix_append _ _

/-- A complementary pair in the hull puts long words at cuts of both parities. -/
theorem pair_condI {x : ℤ → Bool} (hx : x ∈ FC.Yh) (hc : OM.cpl x ∈ FC.Yh) : CondI := by
  intro n
  have hN := noTri_of_mem_Yh hx
  have h0 := isRS_hd hN
  have hy : hd x ∈ FC.Yh := zsh_mem_Yh hx _
  have hy' : OM.cpl (hd x) ∈ FC.Yh := by unfold hd; rw [cpl_zsh]; exact zsh_mem_Yh hc _
  let w := wd (Dz (hd x)) 0 n
  have hw : w.length = n := length_wd _ _ _
  have fr : Fr (hd x 0) w ∈ Lg FC.Yh := by
    refine ⟨hd x,hy,-1,(wd_Fr_iff (hN.zsh _) _ _ _).2 ⟨?_,?_,?_⟩⟩
    · rw [show (-1 : ℤ)+1 = 0 by norm_num,zsh_zero]; exact h0
    · norm_num; change x (st x) = x (0+st x); rw [zero_add]
    · rw [show (-1 : ℤ)+1 = 0 by norm_num,zsh_zero,hw]; rfl
  have fr' : Fr (!(hd x 0)) w ∈ Lg FC.Yh := by
    have s : Fr (!(hd x 0)) w ∈ Lg (flip {hd x}) := by
      rw [Lg_flip,cw_Fr,Bool.not_not]
      refine ⟨hd x,rfl,-1,(wd_Fr_iff (hN.zsh _) _ _ _).2 ⟨?_,?_,?_⟩⟩
      · rw [show (-1 : ℤ)+1 = 0 by norm_num,zsh_zero]; exact h0
      · norm_num; change x (st x) = x (0+st x); rw [zero_add]
      · rw [show (-1 : ℤ)+1 = 0 by norm_num,zsh_zero,hw]; rfl
    refine Lg_mono ?_ s
    intro u hu
    have hu : OM.cpl u = hd x := hu
    rw [← cpl_cpl u,hu]; exact hy'
  obtain ⟨i,hi,pi⟩ := parity_Fr fr
  obtain ⟨j,hj,pj⟩ := parity_Fr fr'
  rw [hw] at hi hj
  exact ⟨i,j,hi.trans hj.symm,by rw [pi,pj]; cases hd x 0 <;> decide⟩

/-- With a parity lock no minimal subsystem has its complement in the hull; so there is no free
step. -/
theorem lock_no_free (h : CondII) (A : Ms FC.Yh) : ¬ flip A.1 ⊆ FC.Yh := by
  intro s
  obtain ⟨x,hx⟩ := A.2.2.cpl.ne
  have hx : OM.cpl x ∈ A.1 := hx
  exact condI_iff.1 (pair_condI (s (show OM.cpl x ∈ A.1 from hx)) (A.2.1 hx)) h

/-- Proposition 1(b): exactly one of three cases. -/
theorem proposition_one_b (fin : Finite (Ms FC.Yh)) :
    (CondII ∧ ∀ A : Ms FC.Yh, flip A.1 ≠ A.1) ∨
    (¬ CondII ∧ FC.Yh = Xs ∧ MinSub Xs) ∨
    (¬ CondII ∧ FC.Yh ≠ Xs ∧ (∃ A : Ms FC.Yh, flip A.1 = A.1) ∧
      ∀ A : Ms FC.Yh, flip A.1 = A.1 → ∀ n > 0, IsPeriodicPt (der (dc_base BY)) n A →
        3 ≤ n ∧ 1 ≤ free A n ∧ 2*free A n < n) := by
  have := fin
  have : Finite (Ms BY.Z) := fin
  by_cases c : CondII
  · exact Or.inl ⟨c,fun A s => lock_no_free c A (s.subset.trans A.2.1)⟩
  right
  by_cases h : FC.Yh = Xs
  · left
    refine ⟨c,h,proposition_one_a.resolve_right fun k => k.not_finite ?_⟩
    rw [← h]; infer_instance
  · right
    obtain ⟨A,sub,hA,s⟩ := lemma32 (condI_iff.2 c)
    exact ⟨c,h,⟨⟨A,sub,hA⟩,per_neg (dc_base BY) ⟨A,sub,hA⟩ s (per_of_finite BY _)
      (per_of_finite BY _)⟩,fun A s n n0 p => mixed h A s n0 p⟩

/-- Corollary 7(a) without the statement on the complexity exponent. -/
theorem corollary_seven_a (A : Ms FC.Yh) (s : flip A.1 ⊆ FC.Yh) (p : Per (dc_base BY) A)
    (q : Per (dc_base BY) (neg A s)) : flip A.1 = A.1 ∧ ¬ CondII ∧
    (Tgt.Dekking ∨ ∀ n > 0, IsPeriodicPt (der (dc_base BY)) n A →
      3 ≤ n ∧ 1 ≤ free A n ∧ 2*free A n < n) := by
  have t := per_neg (dc_base BY) A s p q
  refine ⟨t,fun c => lock_no_free c A s,?_⟩
  by_cases h : FC.Yh = Xs
  · left
    intro w hw
    have := mem_Lg_Xs.2 hw
    rw [← h] at this
    exact Lg_Yh this
  · exact Or.inr fun n n0 p => mixed h A t n0 p

end Kol.FS
#print axioms Kol.FS.lemma_two_two
#print axioms Kol.FS.proposition_one_b
#print axioms Kol.FS.corollary_seven_a
