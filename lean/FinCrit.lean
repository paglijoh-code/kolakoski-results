import FinSub
import KolakoskiCore.DZCentre

/-! finitely-many-subsystems: Lemma 2.1, Proposition 1(a) and Proposition 6 (the criterion for
finiteness), for every D-closed set of smooth sequences. -/
namespace Kol.FS
open List Set TT TZ OM FG DZ Function
variable {W A B Y Z H : Set (ℤ → Bool)} {x : ℤ → Bool} {m n : ℕ}

/-- The complement as a minimal subsystem of W, when it lies in W. -/
def neg (A : Ms W) (h : flip A.1 ⊆ W) : Ms W := ⟨flip A.1,h,A.2.2.cpl⟩

lemma der_neg (h : DC W) (A : Ms W) (s : flip A.1 ⊆ W) : der h (neg A s) = der h A :=
  Subtype.ext (DD_flip A.1)

/-- The member is periodic under D. -/
def Per (h : DC W) (A : Ms W) : Prop := A ∈ periodicPts (der h)

lemma Per.iter {h : DC W} {A : Ms W} (p : Per h A) (i : ℕ) : Per h ((der h)^[i] A) := by
  obtain ⟨n,hn,q⟩ := p
  exact ⟨n,hn,q.apply_iterate i⟩

/-- The remark in the proof of Proposition 6. -/
lemma per_neg (h : DC W) (A : Ms W) (s : flip A.1 ⊆ W) (p : Per h A) (q : Per h (neg A s)) :
    flip A.1 = A.1 := by
  obtain ⟨n,hn,p⟩ := p
  obtain ⟨m,hm,q⟩ := q
  have p' : (der h)^[n*m] A = A := p.mul_const m
  have q' : (der h)^[n*m] (neg A s) = neg A s := q.const_mul n
  obtain ⟨k,hk⟩ : ∃ k, n*m = k+1 := ⟨n*m-1,by have := Nat.mul_pos hn hm; omega⟩
  rw [hk,iterate_succ_apply] at p' q'
  rw [der_neg,p'] at q'
  exact congrArg Subtype.val q'.symm

/-- D is onto on the minimal subsystems when it maps W onto W. -/
lemma der_onto (B : Base) : Surjective (der (dc_base B)) := by
  intro Y
  let y : Sh B := ⟨Y.1,Y.2.2.ne,Y.2.2.closed,Y.2.2.inv,Y.2.1⟩
  obtain ⟨A,sub,hA⟩ := exists_minSub (Up y).2.ne (Up y).2.closed (Up y).2.inv
  refine ⟨⟨A,sub.trans (Up y).2.sub,hA⟩,Subtype.ext ?_⟩
  refine eq_of_sub Y.2.2 (der (dc_base B) ⟨A,sub.trans (Up y).2.sub,hA⟩).2.2 ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (sub hx).2

/-- (a) ⇒ (b). -/
lemma per_of_finite (B : Base) [Finite (Ms B.Z)] (A : Ms B.Z) : Per (dc_base B) A :=
  (Finite.injective_iff_surjective.2 (der_onto B)).mem_periodicPts A

/-- D-minimal: D-closed without a smaller D-closed subset. -/
def DMin (H : Set (ℤ → Bool)) : Prop := DC H ∧ ∀ C ⊆ H, DC C → C = H

lemma exists_dmin (h : DC W) : ∃ H ⊆ W, DMin H := by
  obtain ⟨H,sub,m⟩ := zorn_superset_nonempty {C | DC C} (fun c hc ch ne => by
    obtain ⟨T,hT⟩ := ne
    have : Nonempty c := ⟨⟨T,hT⟩⟩
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter fun U hU => (hc hU).closed,fun x => ?_,
      (sInter_subset_of_mem hT).trans (hc hT).sub,fun x hx U hU => (hc hU).der x (hx U hU)⟩,
      fun U hU => sInter_subset_of_mem hU⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun U hU V hV => (ch.total hU hV).elim (fun w => ⟨U,hU,subset_rfl,w⟩)
          fun w => ⟨V,hV,w,subset_rfl⟩) (fun U hU => (hc hU).ne)
        (fun U hU => (hc hU).closed.isCompact) fun U hU => (hc hU).closed
    · simp only [mem_sInter]
      exact forall₂_congr fun U hU => (hc hU).inv x) W h
  exact ⟨H,sub,m.prop,fun C hC h => hC.antisymm (m.le_of_le h hC)⟩

/-- A D-minimal set with a periodic minimal subsystem has only finitely many. -/
lemma dmin_finite (h : DMin H) (A : Ms H) (p : Per h.1 A) : Finite (Ms H) := by
  obtain ⟨n,hn,p⟩ := p
  let f (i : Fin n) : Ms H := (der h.1)^[i] A
  have red (i : ℕ) : ∃ j : Fin n, f j = (der h.1)^[i] A :=
    ⟨⟨i%n,Nat.mod_lt _ hn⟩,p.iterate_mod_apply i⟩
  have U : (⋃ i, (f i).1) = H := by
    refine h.2 _ (iUnion_subset fun i => (f i).2.1) ⟨?_,?_,fun x => ?_,?_,fun x hx => ?_⟩
    · obtain ⟨x,hx⟩ := (f ⟨0,hn⟩).2.2.ne
      exact ⟨x,mem_iUnion.2 ⟨_,hx⟩⟩
    · exact isClosed_iUnion_of_finite fun i => (f i).2.2.closed
    · simp only [mem_iUnion]
      exact exists_congr fun i => (f i).2.2.inv x
    · exact (iUnion_subset fun i => (f i).2.1).trans h.1.sub
    · obtain ⟨i,hi⟩ := mem_iUnion.1 hx
      obtain ⟨j,hj⟩ := red (i+1)
      refine mem_iUnion.2 ⟨j,?_⟩
      rw [hj,iterate_succ_apply']
      exact ⟨x,hi,rfl⟩
  refine Finite.of_surjective f fun Z => ?_
  obtain ⟨x,hx⟩ := Z.2.2.ne
  obtain ⟨i,hi⟩ := mem_iUnion.1 (U.symm.subset (Z.2.1 hx))
  exact ⟨i,Subtype.ext (eq_of_mem (f i).2.2 Z.2.2 hi hx)⟩

/-- Statement (d) of Proposition 6. -/
def Sd (h : DC W) : Prop := (∀ A : Ms W, flip A.1 ⊆ W → flip A.1 ≠ A.1 → ¬ Per h A) ∧
  ∀ H ⊆ W, DMin H → Finite (Ms H)

/-- Statement (e) for one m. -/
def Se (W : Set (ℤ → Bool)) (m : ℕ) : Prop :=
  ∀ Y : Ms W, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, m < v.length → cw v ∉ Lg W

/-- Statement (f). -/
def Sf (W : Set (ℤ → Bool)) : Prop := ∀ A : Ms W, flip A.1 ⊆ W →
  ∃ w ∈ Lg A.1, ∀ Y : Ms W, flip Y.1 ≠ Y.1 → w ∉ Lg Y.1

lemma ok_of_se (h : Se W m) (Z : Ms W) : Ok W m Z.1 := by
  by_cases s : flip Z.1 = Z.1
  · exact Or.inl s
  · exact Or.inr (h Z s)

/-- (e) ⇒ (a), with the bound. -/
theorem se_card (h : DC W) (e : Se W m) :
    (univ : Set (Ms W)).encard ≤ {w ∈ Lg W | w.length = m}.encard := card_le h (ok_of_se e)

/-- (f) ⇒ (a). -/
theorem sf_finite (h : DC W) (f : Sf W) : Finite (Ms W) := by
  by_contra inf
  obtain ⟨A,s,hA⟩ := infinite_case h inf
  obtain ⟨w,hw,no⟩ := f A s
  obtain ⟨Y,p,q⟩ := hA w hw
  exact no Y p q

/-- The derivative of a subsystem does not depend on the set around it. -/
lemma iter_val (h : DC W) (h' : DC H) (A : Ms W) (B : Ms H) (e : A.1 = B.1) (i : ℕ) :
    ((der h)^[i] A).1 = ((der h')^[i] B).1 := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact congrArg (DD '' ·) ih

/-- (c) ⇒ (d). -/
theorem sc_sd (h : DC W) (c : ∀ A : Ms W, flip A.1 ⊆ W → Per h A) : Sd h := by
  refine ⟨fun A s ne p => ne (per_neg h A s p (c _ ?_)),fun H sub hH => ?_⟩
  · change flip (flip A.1) ⊆ W
    rw [flip_flip]; exact A.2.1
  · by_contra inf
    obtain ⟨A,s,-⟩ := infinite_case hH.1 inf
    obtain ⟨n,hn,p⟩ := c ⟨A.1,A.2.1.trans sub,A.2.2⟩ (s.trans sub)
    refine inf (dmin_finite hH A ⟨n,hn,Subtype.ext ?_⟩)
    exact (iter_val h hH.1 ⟨A.1,A.2.1.trans sub,A.2.2⟩ A rfl n).symm.trans (congrArg Subtype.val p)

/-- One m for all members of a periodic orbit. -/
lemma orbit_ok (h : DC W) (d : Sd h) (A : Ms W) (p : Per h A) :
    ∃ m, ∀ i, Ok W m ((der h)^[i] A).1 := by
  have one (i : ℕ) : ∃ m, Ok W m ((der h)^[i] A).1 := by
    by_cases s : flip ((der h)^[i] A).1 = ((der h)^[i] A).1
    · exact ⟨0,Or.inl s⟩
    · exact ok_large h.closed h.inv ((der h)^[i] A).2.2 fun t => d.1 _ t s (p.iter i)
  choose f hf using one
  obtain ⟨n,hn,p⟩ := p
  refine ⟨(Finset.range n).sup f,fun i => ?_⟩
  rw [← p.iterate_mod_apply i]
  exact (hf _).mono (Finset.le_sup (Finset.mem_range.2 (Nat.mod_lt _ hn)))

/-- Cycles repel. -/
lemma repel (h : DC W) (A B : Ms W) (p : Per h A) (ok : ∀ i, Ok W m ((der h)^[i] A).1)
    (k : ∀ N, ∃ n ≥ N, ∃ i, Meet m ((der h)^[i] A).1 ((der h)^[n] B).1) :
    ∃ i, B = (der h)^[i] A := by
  obtain ⟨q,hq,p⟩ := p
  -- a member of the orbit whose n-th image is the given one
  have back (i n : ℕ) : ∃ j < q, (der h)^[n] ((der h)^[j] A) = (der h)^[i] A := by
    refine ⟨(i+n*(q-1))%q,Nat.mod_lt _ hq,?_⟩
    rw [p.iterate_mod_apply,← iterate_add_apply]
    have : n+(i+n*(q-1)) = i+q*n := by
      obtain ⟨r,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [this,iterate_add_apply]
    exact congrArg _ (p.mul_const n)
  have all (N : ℕ) : ∃ j < q, ∃ n ≥ N, Meet n ((der h)^[j] A).1 B.1 := by
    obtain ⟨n,hn,i,c⟩ := k N
    obtain ⟨j,hj,e⟩ := back i n
    refine ⟨j,hj,n,hn,(lifting h ((der h)^[j] A) B (fun i _ => ?_) (e ▸ c)).mono
      (Nat.le_add_left n m)⟩
    rw [← iterate_add_apply]; exact ok _
  by_contra! no
  have bad (j : ℕ) : ∃ N, ∀ n ≥ N, ¬ Meet n ((der h)^[j] A).1 B.1 := by
    by_contra! c
    exact no j (Subtype.ext (eq_of_meet ((der h)^[j] A).2.2 B.2.2 c)).symm
  choose f hf using bad
  obtain ⟨j,hj,n,hn,c⟩ := all ((Finset.range q).sup f)
  exact hf j n ((Finset.le_sup (Finset.mem_range.2 hj)).trans hn) c

/-- Infinitely many indices have a common word of every length. -/
lemma common (f : ℕ → Set (ℤ → Bool)) (ne : ∀ i, (f i).Nonempty) (l : ℕ) :
    ∃ w, w.length = l ∧ ∀ N, ∃ n ≥ N, w ∈ Lg (f n) := by
  choose g hg hl using fun i => some_word (ne i) l
  have : Finite {w : List Bool // w.length = l} := (finite_words l).to_subtype
  obtain ⟨w,hw⟩ := Finite.exists_infinite_fiber
    (fun i => (⟨g i,hl i⟩ : {w : List Bool // w.length = l}))
  refine ⟨w.1,w.2,fun N => ?_⟩
  obtain ⟨n,hn,q⟩ := (Set.infinite_coe_iff.1 hw).exists_gt N
  exact ⟨n,q.le,by have := congrArg Subtype.val hn; exact this ▸ hg n⟩

/-- Under (d) every member is periodic. -/
theorem sd_per (h : DC W) (d : Sd h) (B : Ms W) : Per h B := by
  let Q (w : List Bool) : Prop := ∀ N, ∃ n ≥ N, w ∈ Lg ((der h)^[n] B).1
  have fac (u v : List Bool) (i : u <:+: v) (hv : Q v) : Q u := fun N => by
    obtain ⟨n,a,b⟩ := hv N; exact ⟨n,a,Lg_infix i b⟩
  obtain ⟨x,hx⟩ := limit Q fac fun l => by
    obtain ⟨w,e,hw⟩ := common (fun n => ((der h)^[n] B).1) (fun n => ((der h)^[n] B).2.2.ne) l
    exact ⟨w,hw,e.ge⟩
  have sub : Pt Q ⊆ W := sub_of_words h.closed h.inv fun w hw => by
    obtain ⟨n,-,k⟩ := pt_word hw 0
    exact Lg_mono ((der h)^[n] B).2.1 k
  have hP : DC (Pt Q) := by
    refine ⟨⟨x,hx⟩,closed_pt Q,pt_inv Q,sub.trans h.sub,fun y hy a l => ?_⟩
    have k : wd (DD y) a l ∈ Lg (DD '' Pt Q) := wd_mem_Lg (mem_image_of_mem DD hy) a l
    obtain ⟨c,hc⟩ := (Lg_DD (fun z hz => h.noTri z (sub hz)) (pt_inv Q)).1 k
    intro N
    obtain ⟨n,hn,hw⟩ := pt_word hc N
    refine ⟨n+1,by omega,?_⟩
    rw [iterate_succ_apply']
    exact (Lg_DD (fun z hz => h.noTri z (((der h)^[n] B).2.1 hz)) ((der h)^[n] B).2.2.inv).2 ⟨c,hw⟩
  obtain ⟨H,sH,hH⟩ := exists_dmin hP
  have fH := d.2 H (sH.trans sub) hH
  obtain ⟨A,sA,hA⟩ := exists_minSub hH.1.ne hH.1.closed hH.1.inv
  -- an eventually periodic member of H is a periodic member of W
  let up (Z : Ms H) : Ms W := ⟨Z.1,Z.2.1.trans (sH.trans sub),Z.2.2⟩
  obtain ⟨i,j,ij,q⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (der hH.1)^[i] ⟨A,sA,hA⟩
  wlog lt : i < j generalizing i j
  · exact this j i ij.symm q.symm (by omega)
  let C := (der hH.1)^[i] ⟨A,sA,hA⟩
  have pC : Per h (up C) := by
    have t := iterate_add_apply (der hH.1) (j-i) i ⟨A,sA,hA⟩
    rw [Nat.sub_add_cancel lt.le] at t
    exact ⟨j-i,by omega,Subtype.ext ((iter_val h hH.1 (up C) C rfl (j-i)).trans
      (congrArg Subtype.val (t.symm.trans q.symm)))⟩
  obtain ⟨m,ok⟩ := orbit_ok h d (up C) pC
  obtain ⟨w,hw,l⟩ := some_word C.2.2.ne m
  have k := pt_word (Lg_mono (C.2.1.trans sH) hw)
  obtain ⟨i,hi⟩ := repel h (up C) B pC ok fun N => by
    obtain ⟨n,hn,b⟩ := k N
    exact ⟨n,hn,0,w,hw,b,l.ge⟩
  rw [hi]; exact pC.iter i

/-- (d) ⇒ (a). -/
theorem sd_finite (h : DC W) (d : Sd h) : Finite (Ms W) := by
  by_contra inf
  have : Infinite (Ms W) := not_finite_iff_infinite.1 inf
  let f := Infinite.natEmbedding (Ms W)
  obtain ⟨A,hA,hw⟩ := limit_min (fun w => ∀ N, ∃ n ≥ N, w ∈ Lg (f n).1)
    (fun u v i hv N => by obtain ⟨n,a,b⟩ := hv N; exact ⟨n,a,Lg_infix i b⟩) fun l => by
      obtain ⟨w,e,hw⟩ := common (fun n => (f n).1) (fun n => (f n).2.2.ne) l
      exact ⟨w,hw,e.ge⟩
  have sub : A ⊆ W := sub_of_words h.closed h.inv fun w q => by
    obtain ⟨n,-,k⟩ := hw w q 0
    exact Lg_mono (f n).2.1 k
  let C : Ms W := ⟨A,sub,hA⟩
  have pC := sd_per h d C
  obtain ⟨m,ok⟩ := orbit_ok h d C pC
  obtain ⟨w,q,l⟩ := some_word hA.ne m
  have orb : (range fun i => (der h)^[i] C).Finite := by
    obtain ⟨n,hn,p⟩ := pC
    refine ((Finset.range n).finite_toSet.image fun i => (der h)^[i] C).subset ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨i%n,by simpa using Nat.mod_lt _ hn,p.iterate_mod_apply i⟩
  have big : {n | w ∈ Lg (f n).1}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨N,hN⟩ => ?_
    obtain ⟨n,a,b⟩ := hw w q (N+1)
    have := hN b
    omega
  refine big (Set.Finite.subset (orb.preimage f.injective.injOn) fun n hn => ?_)
  obtain ⟨i,e⟩ := repel h C (f n) pC ok fun N => by
    obtain ⟨r,hr,p⟩ := sd_per h d (f n)
    refine ⟨r*N,Nat.le_mul_of_pos_left N hr,0,w,q,?_,l.ge⟩
    have : (der h)^[r*N] (f n) = f n := p.mul_const N
    rw [this]; exact hn
  exact ⟨i,e.symm⟩

/-- Proposition 6, for the hull of K, for the space of all smooth sequences, and for every closed
shift-invariant set of smooth sequences that D maps onto itself. -/
theorem proposition_six (B : Base) : [Finite (Ms B.Z),
    ∀ A : Ms B.Z, Per (dc_base B) A,
    ∀ A : Ms B.Z, flip A.1 ⊆ B.Z → Per (dc_base B) A,
    Sd (dc_base B),
    ∃ m ≥ 3, Se B.Z m,
    Sf B.Z].TFAE := by
  have sym [Finite (Ms B.Z)] (A : Ms B.Z) (s : flip A.1 ⊆ B.Z) : flip A.1 = A.1 :=
    per_neg _ A s (per_of_finite B _) (per_of_finite B _)
  tfae_have 1 → 2 := fun _ A => per_of_finite B A
  tfae_have 2 → 3 := fun h A _ => h A
  tfae_have 3 → 4 := sc_sd _
  tfae_have 4 → 1 := sd_finite _
  tfae_have 1 → 5 := by
    intro
    have one (Y : Ms B.Z) : ∃ m, flip Y.1 ≠ Y.1 → ∀ v ∈ Lg Y.1, m < v.length → cw v ∉ Lg B.Z := by
      by_cases s : flip Y.1 = Y.1
      · exact ⟨0,fun t => absurd s t⟩
      · obtain ⟨m,hm⟩ := ok_large B.closed B.inv Y.2.2 fun t => s (sym Y t)
        exact ⟨m,fun t => hm.resolve_left t⟩
    choose f hf using one
    obtain ⟨N,hN⟩ := (Set.finite_range f).bddAbove
    exact ⟨max N 3,le_max_right _ _,fun Y t v hv l =>
      hf Y t v hv (((hN ⟨Y,rfl⟩).trans (le_max_left _ _)).trans_lt l)⟩
  tfae_have 5 → 1 := fun ⟨m,_,h⟩ => finite_of_ok (dc_base B) (ok_of_se h)
  tfae_have 1 → 6 := by
    intro _ A s
    obtain ⟨n,hn⟩ := separate (univ : Set (Ms B.Z)) finite_univ
    obtain ⟨w,hw,l⟩ := some_word A.2.2.ne n
    refine ⟨w,hw,fun Y t k => t ?_⟩
    obtain rfl := hn A trivial Y trivial ⟨w,hw,k,l.ge⟩
    exact sym A s
  tfae_have 6 → 1 := sf_finite (dc_base B)
  tfae_finish

/-- The final remark of 2.3: the implications that hold for every D-closed set of smooth
sequences. -/
theorem remark_general (h : DC W) :
    ((∀ A : Ms W, Per h A) → ∀ A : Ms W, flip A.1 ⊆ W → Per h A) ∧
    ((∀ A : Ms W, flip A.1 ⊆ W → Per h A) → Sd h) ∧ (Sd h → Finite (Ms W)) ∧
    ((∃ m, Se W m) → Finite (Ms W)) ∧ (Sf W → Finite (Ms W)) :=
  ⟨fun p A _ => p A,sc_sd h,sd_finite h,fun ⟨_,e⟩ => finite_of_ok h (ok_of_se e),sf_finite h⟩

/-- Lemma 2.1(a): only the forward orbit is used. -/
theorem all_free (A : Ms Xs) (s : ∀ i, flip ((der (dc_base BX))^[i] A).1 =
    ((der (dc_base BX))^[i] A).1) : A.1 = Xs := by
  let sh (Z : Ms Xs) : Sh BX := ⟨Z.1,Z.2.2.ne,Z.2.2.closed,Z.2.2.inv,Z.2.1⟩
  have key (c : Bool) (t : List Bool) : ∀ Z : Ms Xs,
      (∀ i, flip ((der (dc_base BX))^[i] Z).1 = ((der (dc_base BX))^[i] Z).1) →
      W c t ∈ Lg Z.1 := by
    induction t using List.reverseRecOn with
    | nil =>
      intro Z s
      have s0 : flip Z.1 = Z.1 := s 0
      obtain ⟨x,hx⟩ := Z.2.2.ne
      have one : [x 0] ∈ Lg Z.1 := ⟨x,hx,0,by simp [wd]⟩
      change [c] ∈ Lg Z.1
      by_cases h : x 0 = c
      · exact h ▸ one
      · rw [← s0,Lg_flip]
        have : cw [c] = [x 0] := by
          revert h; cases x 0 <;> cases c <;> simp [cw]
        rw [this]; exact one
    | append_singleton t b ih =>
      intro Z s
      have s0 : flip Z.1 = Z.1 := s 0
      have k := ih (der (dc_base BX) Z) fun i => s (i+1)
      obtain ⟨u,hu⟩ := E_mem_of_T (Y := sh Z) k
      have hu : E u (W c t) ∈ Lg Z.1 := hu
      rw [show W c (t ++ [b]) = E b (W c t) from Wf_snoc _ _ _]
      by_cases q : u = b
      · exact q ▸ hu
      · rw [← s0,Lg_flip,cw,← E_not_map]
        rwa [show (!b) = u by revert q; cases u <;> cases b <;> simp]
  exact eq_Xs_of_tiles (Y := sh A) fun n => ⟨n,le_rfl,fun c t _ => key c t A s⟩

/-- Lemma 2.1(b). -/
theorem onto_X : Surjective (der (dc_base BX)) := der_onto BX

/-- Proposition 1(a). -/
theorem proposition_one_a : MinSub Xs ∨ Infinite (Ms Xs) := by
  by_cases f : Finite (Ms Xs)
  · left
    have : Finite (Ms BX.Z) := f
    have sym (A : Ms Xs) : flip A.1 = A.1 := by
      have s : flip A.1 ⊆ Xs := fun x hx => by
        have := cpl_mem_Xs (A.2.1 hx)
        rwa [cpl_cpl] at this
      exact per_neg (dc_base BX) A s (per_of_finite BX _) (per_of_finite BX _)
    obtain ⟨A,sub,hA⟩ := exists_minSub nonempty_Xs isClosed_Xs Xs_inv
    have := all_free ⟨A,sub,hA⟩ fun i => sym _
    exact this ▸ hA
  · exact Or.inr (not_finite_iff_infinite.1 f)

/-- X is minimal exactly when it has finitely many minimal subsystems, and exactly when each of them
is periodic under D. -/
theorem minimal_iff : (MinSub Xs ↔ Finite (Ms Xs)) ∧
    (MinSub Xs ↔ ∀ A : Ms Xs, Per (dc_base BX) A) := by
  have a : MinSub Xs ↔ Finite (Ms Xs) := by
    refine ⟨fun h => ?_,fun h => proposition_one_a.resolve_right fun k => k.not_finite h⟩
    have : Subsingleton (Ms Xs) :=
      ⟨fun A B => Subtype.ext ((eq_of_sub h A.2.2 A.2.1).trans (eq_of_sub h B.2.2 B.2.1).symm)⟩
    infer_instance
  exact ⟨a,a.trans ((proposition_six BX).out 1 2)⟩

end Kol.FS
#print axioms Kol.FS.proposition_six
#print axioms Kol.FS.se_card
#print axioms Kol.FS.remark_general
#print axioms Kol.FS.all_free
#print axioms Kol.FS.proposition_one_a
#print axioms Kol.FS.minimal_iff
