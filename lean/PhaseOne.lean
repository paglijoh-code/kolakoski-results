import PhaseBase
import ChInst
import WidthLimit

/-! strip-phases, first theorem: with infinitely many parity histories and finitely many minimal
subsystems, every late strip contains long words of a cycle with a free step, with all their legal
branches (results/structure/strip-phases). -/
namespace Kol.Stp
open List Set Function
open Kol.OM (Lg MinSub)
open Kol.FS (Ms plus flip)
open Kol.CH (later turns)
variable {A : ℕ → Set (ℤ → Bool)} {p L i j h m n r s e s' e' t G : ℕ} {W V g : List Bool}

/-! ### Copies in a prescribed order -/

/-- Disjoint copies inside [s,e], in the order of the list: the entry (W,g) asks for a copy of W
whose first bits are g. -/
def Placed : ℕ → ℕ → List (List Bool × List Bool) → Prop
  | _, _, [] => True
  | s, e, q::R => ∃ v ≥ s, v+q.1.length ≤ e ∧ seg v (v+q.1.length) = q.1 ∧
      phs q.2.length v = q.2 ∧ Placed (v+q.1.length) e R

lemma Placed.mono {R} (H : Placed s e R) (a : s' ≤ s) (b : e ≤ e') : Placed s' e' R := by
  induction R generalizing s s' with
  | nil => trivial
  | cons q R ih =>
    obtain ⟨v,v1,v2,v3,v4,v5⟩ := H
    exact ⟨v,a.trans v1,v2.trans b,v3,v4,ih v5 le_rfl⟩

/-- Copies of longer words give copies of prefixes. -/
lemma Placed.prefix {R : List (List Bool × List Bool)} (f : List Bool → List Bool)
    (hf : ∀ q ∈ R, q.1 <+: f q.1) (H : Placed s e (R.map fun q => (f q.1,q.2))) :
    Placed s e R := by
  induction R generalizing s with
  | nil => trivial
  | cons q R ih =>
    obtain ⟨v,v1,v2,v3,v4,v5⟩ := H
    have pre := hf q mem_cons_self
    have l := pre.length_le
    dsimp only at v2 v3 v5
    refine ⟨v,v1,by omega,?_,v4,?_⟩
    · have a : seg v (v+q.1.length) <+: f q.1 := by
        rw [← v3]
        exact ⟨_,seg_append (Nat.le_add_right _ _) (Nat.add_le_add_left l v)⟩
      exact (List.prefix_of_prefix_length_le a pre (by rw [length_seg]; omega)).eq_of_length
        (by rw [length_seg]; omega)
    · exact (ih (fun a b => hf a (mem_cons_of_mem _ b)) v5).mono (by omega) le_rfl

/-- The bounded gaps give every list of requests in order. -/
lemma placed {i : ℕ} (H : ∀ W g, W.length = n → g.length = h → W ∈ Lg (A i) → Leg A i g W →
      ∀ s e, 1 ≤ s → s+G ≤ e → seg s e ∈ Lg (A i) →
        ∃ v ≥ s, v+n ≤ e ∧ seg v (v+n) = W ∧ phs h v = g)
    (R : List (List Bool × List Bool))
    (hR : ∀ q ∈ R, q.1.length = n ∧ q.2.length = h ∧ q.1 ∈ Lg (A i) ∧ Leg A i q.2 q.1)
    (s1 : 1 ≤ s) (l : s+R.length*G ≤ e) (hs : seg s e ∈ Lg (A i)) : Placed s e R := by
  induction R generalizing s with
  | nil => trivial
  | cons q R ih =>
    obtain ⟨a,b,c,d⟩ := hR q mem_cons_self
    rw [length_cons,Nat.succ_mul] at l
    obtain ⟨v,v1,v2,v3,v4⟩ := H q.1 q.2 a b c d s (s+G) s1 le_rfl
      (DZ.Lg_infix (FS.seg_infix le_rfl (by omega) (by omega)) hs)
    refine ⟨v,v1,by omega,by rw [a]; exact v3,by rw [b]; exact v4,?_⟩
    exact ih (fun x hx => hR x (mem_cons_of_mem _ hx)) (by omega) (by omega)
      (DZ.Lg_infix (FS.seg_infix (by omega) (by omega) le_rfl) hs)

/-! ### Trees with prescribed split levels -/

/-- A binary tree of bit lists: both bits continue at the levels in f, exactly one at the others. -/
structure Tree (f : ℕ → Prop) (T : Set (List Bool)) : Prop where
  root : [] ∈ T
  parent : ∀ g c, g++[c] ∈ T → g ∈ T
  both : ∀ g ∈ T, f g.length → ∀ c, g++[c] ∈ T
  one : ∀ g ∈ T, ¬ f g.length → ∃! c, g++[c] ∈ T

/-- Inside [s,e] all words of length L of A 0 have copies along a tree whose split levels are the
free steps of the cycle; up to r requests can be met disjointly in any order. -/
def Rich (A : ℕ → Set (ℤ → Bool)) (L h r s e : ℕ) : Prop :=
  ∃ T : List Bool → Set (List Bool), (∀ W ∈ Lg (A 0), W.length = L → Tree (Free A) (T W)) ∧
    ∀ R : List (List Bool × List Bool), R.length ≤ r →
      (∀ q ∈ R, q.1 ∈ Lg (A 0) ∧ q.1.length = L ∧ q.2 ∈ T q.1 ∧ q.2.length = h) → Placed s e R

lemma Rich.mono (H : Rich A L h r s e) (a : s' ≤ s) (b : e ≤ e') : Rich A L h r s' e' := by
  obtain ⟨T,h1,h2⟩ := H
  exact ⟨T,h1,fun R l hR => (h2 R l hR).mono a b⟩

lemma Cycle.tree (C : Cycle A p) (H : Long A L) (k : L ≤ W.length) (h : W ∈ Lg (A 0)) :
    Tree (Free A) {g | Leg A 0 g W} where
  root := trivial
  parent g c l := (leg_snoc.1 l).1
  both g l f c := C.leg_free h l (by rwa [Nat.zero_add]) c
  one g l f := C.leg_locked H k h l (by rwa [Nat.zero_add])

/-- A long block of A 0 is rich. -/
lemma Cycle.rich (C : Cycle A p) {K : ℕ} (H : Long A K) (L h : ℕ) : ∃ G, ∀ r s e, 1 ≤ s →
    s+r*G ≤ e → seg s e ∈ Lg (A 0) → Rich A L h r s e := by
  have ext (W : List Bool) : ∃ V, W ∈ Lg (A 0) → W.length = L →
      W <+: V ∧ V.length = max L K ∧ V ∈ Lg (A 0) := by
    by_cases a : W ∈ Lg (A 0) ∧ W.length = L
    · obtain ⟨⟨x,hx,b,e⟩,l⟩ := a
      refine ⟨TT.wd x b (max L K),fun _ _ => ⟨?_,TT.length_wd _ _ _,OM.wd_mem_Lg hx _ _⟩⟩
      rw [← e,l]
      obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (le_max_left L K)
      rw [hq,TT.wd_add]
      exact prefix_append _ _
    · exact ⟨[],fun b c => absurd ⟨b,c⟩ a⟩
  choose f hf using ext
  obtain ⟨G,hG⟩ := C.supply_all H (le_max_right L K) h
  refine ⟨G,fun r s e s1 se hs => ⟨fun W => {g | Leg A 0 g (f W)},fun W hW l => ?_,
    fun R l hR => ?_⟩⟩
  · obtain ⟨-,b,c⟩ := hf W hW l
    exact C.tree H (by rw [b]; exact le_max_right _ _) c
  · refine Placed.prefix f (fun q hq => (hf q.1 (hR q hq).1 (hR q hq).2.1).1)
      (placed (hG 0) _ (fun q' hq' => ?_) s1 ?_ hs)
    · obtain ⟨q,hq,rfl⟩ := mem_map.1 hq'
      obtain ⟨a,b,c,d⟩ := hR q hq
      obtain ⟨-,b,c'⟩ := hf q.1 a b
      exact ⟨b,d,c',c⟩
    · rw [length_map]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right G l) s).trans se

/-! ### The cycles of a finite family of members -/

variable (fin : Finite (Ms FC.Yh))

lemma cycle (Y : Ms FC.Yh) : Cycle (later fin Y) (turns fin) where
  min i := ((plus fin)^[i] Y).2.2
  sub i := ((plus fin)^[i] Y).2.1
  der := (CH.later_cyc fin Y).der
  per := (CH.later_cyc fin Y).per
  pos := CH.turns_pos fin
  out i := FS.flip_out fin ((plus fin)^[i+1] Y)

lemma exists_long : ∃ L, ∀ Y : Ms FC.Yh, Long (later fin Y) L := by
  obtain ⟨L,hL⟩ := FS.apart_all fin
  exact ⟨L,fun Y i f => hL ((plus fin)^[i+1] Y) f⟩

lemma later_shift (Y : Ms FC.Yh) (j : ℕ) :
    later fin ((plus fin)^[j] Y) = fun i => later fin Y (j+i) := by
  funext i
  unfold later
  rw [← iterate_add_apply,Nat.add_comm]

lemma free_shift (Y : Ms FC.Yh) (j t : ℕ) :
    Free (later fin ((plus fin)^[j] Y)) t ↔ Free (later fin Y) (j+t) := by
  rw [later_shift]; exact Iff.rfl

/-- A member has a free step somewhere on its cycle. -/
def HasFree (Y : Ms FC.Yh) : Prop := ∃ t, Free (later fin Y) t

lemma locked_marks {D : ℕ} {Y : Ms FC.Yh} (H : Long (later fin Y) D) (f : ¬ HasFree fin Y)
    {u v : ℕ} (hu : seg u (u+D) ∈ Lg Y.1) (e : seg u (u+D) = seg v (v+D)) (h : ℕ) :
    phs h u = phs h v := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [phs_snoc,phs_snoc,ih]
    by_contra q
    have l : (seg u (u+D)).length = D := by rw [length_seg]; omega
    exact f ⟨0+h,(cycle fin Y).first_difference (i := 0) H l.ge hu (by rw [l]) (by rw [l,e]) ih
      fun b => q (by rw [b])⟩

lemma card_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ] [Inhabited γ] (S : Finset α)
    (f : α → β) (g : α → γ) (H : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) :
    (S.image g).card ≤ (S.image f).card := by
  classical
  let q : β → γ := fun b => if h : ∃ x ∈ S, f x = b then g h.choose else default
  refine le_trans (Finset.card_le_card (t := (S.image f).image q) fun c hc => ?_)
    Finset.card_image_le
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hc
  refine Finset.mem_image.2 ⟨f x,Finset.mem_image_of_mem _ hx,?_⟩
  have h : ∃ y ∈ S, f y = f x := ⟨x,hx,rfl⟩
  change (if h : ∃ y ∈ S, f y = f x then g h.choose else default) = g x
  rw [dite_eq_left h]
  exact H _ h.choose_spec.1 x hx h.choose_spec.2

/-- Every late strip contains a block of prescribed length of a member with a free step. -/
theorem free_block (inf : Strips.InfiniteMarks) (D : ℕ) : ∃ B, ∀ a ≥ B, ∃ x ≥ a, x+D ≤ P a ∧
    ∃ Y : Ms FC.Yh, HasFree fin Y ∧ seg x (x+D) ∈ Lg Y.1 := by
  obtain ⟨K,hK⟩ := exists_long fin
  -- it is enough to treat long blocks
  suffices H : ∀ D ≥ K, ∃ B, ∀ a ≥ B, ∃ x ≥ a, x+D ≤ P a ∧
      ∃ Y : Ms FC.Yh, HasFree fin Y ∧ seg x (x+D) ∈ Lg Y.1 by
    obtain ⟨B,hB⟩ := H (max D K) (le_max_right _ _)
    refine ⟨B,fun a ha => ?_⟩
    obtain ⟨x,x1,x2,Y,f,hY⟩ := hB a ha
    have := le_max_left D K
    exact ⟨x,x1,by omega,Y,f,DZ.Lg_infix (FS.seg_infix le_rfl (by omega) (by omega)) hY⟩
  intro D KD
  obtain ⟨G,hG⟩ := FS.visits D
  let N := (List.finite_length_eq Bool G).toFinset
  obtain ⟨h,B,hB⟩ := Strips.stripCriterion.1 inf (G+N.card)
  refine ⟨B,fun a ha => ?_⟩
  by_contra! bad
  refine absurd (hB a ha) (not_lt.2 ?_)
  have cover : Strips.labels a h ⊆ (Finset.Ico a (a+G)).image (phs h) ∪
      (Finset.Icc (a+G) (P a)).image (phs h) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨x1,x2⟩ := Finset.mem_Icc.1 hx
    rcases Nat.lt_or_ge x (a+G) with l | l
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨x1,l⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨l,x2⟩))
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (by simp)) ?_))
  refine (card_factor _ (fun x => seg (x-G) x) _ fun x hx y hy e => ?_).trans
    (Finset.card_le_card fun w hw => ?_)
  · obtain ⟨x1,x2⟩ := Finset.mem_Icc.1 hx
    obtain ⟨y1,y2⟩ := Finset.mem_Icc.1 hy
    obtain ⟨i,i1,i2,Y,hY⟩ := hG (x-G)
    have part {u v : ℕ} (hu : u ≤ v) (hv : v ≤ G) :
        seg (x-G+u) (x-G+v) = seg (y-G+u) (y-G+v) := by
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
      have e : seg (x-G) (x-G+G) = seg (y-G) (y-G+G) := by
        rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]; exact e
      rw [← Nat.add_assoc,← Nat.add_assoc,← TT.ofFn_k,← TT.ofFn_k]
      congr 1
      funext m
      have l := RO.seg_get (x-G) G (u+m) (by omega)
      rw [e,RO.seg_get (y-G) G (u+m) (by omega)] at l
      simpa [Nat.add_assoc] using l.symm
    obtain ⟨o,rfl⟩ := Nat.exists_eq_add_of_le i1
    have w1 := part (u := o) (v := o+D) (by omega) (by omega)
    have w2 := part (u := o) (v := G) (by omega) le_rfl
    rw [← Nat.add_assoc,← Nat.add_assoc] at w1
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at w2
    have f : ¬ HasFree fin Y := fun f => bad (x-G+o) (by omega) (by omega) Y f hY
    have m := locked_marks fin (fun i a b c d => hK Y i a b c (KD.trans d)) f hY w1 h
    rw [← Bf_seg h (show x-G+o ≤ x by omega),← Bf_seg h (show y-G+o ≤ y by omega),m,w2]
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨x1,-⟩ := Finset.mem_Icc.1 hx
    refine (List.finite_length_eq Bool G).mem_toFinset.2 ?_
    change (seg (x-G) x).length = G
    rw [length_seg]; omega

/-- **First theorem.** For every late a there is a member Y with a free step on its cycle such
that, for all j ≤ J at once, the strip from P^j(a) to P^(j+1)(a) contains all words of length L
of the j-th later member, with all branches of a tree whose split levels are the free steps
j+t, disjointly and in any order of up to r requests. -/
theorem prescribed_strips (inf : Strips.InfiniteMarks) (L h r J : ℕ) : ∃ B, ∀ a ≥ B,
    ∃ Y : Ms FC.Yh, HasFree fin Y ∧ ∀ j ≤ J,
      Rich (later fin ((plus fin)^[j] Y)) L h r (P^[j] a) (P^[j+1] a) := by
  obtain ⟨K,hK⟩ := exists_long fin
  choose f hf using fun Y : Ms FC.Yh => (cycle fin Y).rich (hK Y) L h
  have := fin
  obtain ⟨G,hG⟩ := (Set.finite_range f).bddAbove
  obtain ⟨B,hB⟩ := free_block fin inf (K+r*G)
  refine ⟨B+1,fun a ha => ?_⟩
  obtain ⟨x,x1,x2,Y,hY,w⟩ := hB a (by omega)
  refine ⟨Y,hY,fun j _ => ?_⟩
  have low (j : ℕ) : P^[j] x+(K+r*G) ≤ P^[j] (x+(K+r*G)) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      simp only [iterate_succ_apply']
      have := FS.P_step_ge (show P^[j] x ≤ P^[j] (x+(K+r*G)) by omega)
      omega
  have g := ((cycle fin Y).follows (hK Y) (i := 0) (by omega) w j).2
  rw [Nat.zero_add] at g
  have pos : x ≤ P^[j] x := by
    clear * -
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (le_P _)
  refine (hf ((plus fin)^[j] Y) r (P^[j] x) (P^[j] (x+(K+r*G))) (by omega) ?_ g).mono
    (P_iter_mono j x1) ?_
  · have := Nat.mul_le_mul_left r (hG ⟨(plus fin)^[j] Y,rfl⟩)
    have := low j
    omega
  · rw [iterate_succ_apply]
    exact P_iter_mono j x2

/-- Two phases of one cycle: at most m steps lead from one to the other. -/
lemma reach (Z : Ms FC.Yh) (u i : ℕ) :
    ∃ j < Nat.card (Ms FC.Yh), (plus fin)^[j+u] Z = (plus fin)^[i] Z := by
  have := fin
  have : Fintype (Ms FC.Yh) := Fintype.ofFinite _
  classical
  set d := minimalPeriod (plus fin) Z with hd
  have per : IsPeriodicPt (plus fin) (turns fin) Z := Subtype.ext (by
    have := (cycle fin Z).per 0
    rwa [Nat.zero_add] at this)
  have d0 : 0 < d := per.minimalPeriod_pos (CH.turns_pos fin)
  have le : d ≤ Nat.card (Ms FC.Yh) := by
    rw [Nat.card_eq_fintype_card]
    have := Finset.card_le_univ ((Finset.range d).image fun j => (plus fin)^[j] Z)
    rwa [Finset.card_image_of_injOn,Finset.card_range] at this
    intro a ha b hb e
    exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) e
  refine ⟨(i+(d-1)*u)%d,(Nat.mod_lt _ d0).trans_le le,?_⟩
  rw [← iterate_mod_minimalPeriod_eq (n := _+u),← hd,
    ← iterate_mod_minimalPeriod_eq (n := i),← hd]
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d from d0)
  have : (i+(d-1)*u)%d+u ≡ i [MOD d] :=
    calc (i+(d-1)*u)%d+u ≡ (i+(d-1)*u)+u [MOD d] := (Nat.mod_modEq _ d).add_right u
      _ = i+d*u := by rw [hc,Nat.add_sub_cancel_left]; ring
      _ ≡ i [MOD d] := by simp [Nat.ModEq]
  exact congrArg (fun n => (plus fin)^[n] Z) this

/-- With m members every split height t is prescribed in one of the first m strips. -/
theorem within {Y : Ms FC.Yh} (H : HasFree fin Y) (t : ℕ) :
    ∃ j < Nat.card (Ms FC.Yh), Free (later fin ((plus fin)^[j] Y)) t := by
  obtain ⟨u,hu⟩ := H
  obtain ⟨j,hj,e⟩ := reach fin Y t u
  refine ⟨j,hj,(free_shift fin Y _ t).2 ?_⟩
  unfold Free later at hu ⊢
  rwa [iterate_succ_apply',e,← iterate_succ_apply' (plus fin)]

/-- If all members with a free step lie on the cycle of Z, that cycle can be fixed in advance:
each of its phases occurs in one of m successive late strips. -/
theorem one_cycle (inf : Strips.InfiniteMarks) (Z : Ms FC.Yh)
    (only : ∀ Y, HasFree fin Y → ∃ i, Y = (plus fin)^[i] Z) (L h r : ℕ) : ∃ B, ∀ a ≥ B, ∀ i,
    ∃ j < Nat.card (Ms FC.Yh), Rich (later fin ((plus fin)^[i] Z)) L h r (P^[j] a) (P^[j+1] a) := by
  obtain ⟨B,hB⟩ := prescribed_strips fin inf L h r (Nat.card (Ms FC.Yh))
  refine ⟨B,fun a ha i => ?_⟩
  obtain ⟨Y,f,H⟩ := hB a ha
  obtain ⟨u,rfl⟩ := only Y f
  obtain ⟨j,hj,e⟩ := reach fin Z u i
  rw [iterate_add_apply] at e
  exact ⟨j,hj,e ▸ H j hj.le⟩

/-- With J = m-1: every split height is prescribed in one of m successive strips. -/
theorem heights_within (inf : Strips.InfiniteMarks) (L h r : ℕ) : ∃ B, ∀ a ≥ B, ∃ Y : Ms FC.Yh,
    ∀ t, ∃ j < Nat.card (Ms FC.Yh), Free (later fin ((plus fin)^[j] Y)) t ∧
      Rich (later fin ((plus fin)^[j] Y)) L h r (P^[j] a) (P^[j+1] a) := by
  obtain ⟨B,hB⟩ := prescribed_strips fin inf L h r (Nat.card (Ms FC.Yh))
  refine ⟨B,fun a ha => ?_⟩
  obtain ⟨Y,f,H⟩ := hB a ha
  refine ⟨Y,fun t => ?_⟩
  obtain ⟨j,hj,e⟩ := within fin f t
  exact ⟨j,hj,e,H j hj.le⟩

end Kol.Stp
#print axioms Kol.Stp.prescribed_strips
#print axioms Kol.Stp.within
#print axioms Kol.Stp.one_cycle
#print axioms Kol.Stp.heights_within
