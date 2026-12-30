import FinFreq
import StatCycle
import StatDecode

/-! strip-phases: cycles of minimal subsystems, their free steps, the legal branches over a word,
and the bounded gaps between copies with prescribed bits (results/structure/strip-phases). -/
namespace Kol.Stp
open List Set Function
open Kol.TT (zsh Xs wd IsRS Dz rs NoTri length_wd wd_zsh)
open Kol.TZ (hd DD isRS_hd)
open Kol.OM (Lg MinSub inv_all wd_mem_Lg)
open Kol.FG (lf lf_mem Dz_lf lf_Dz)
open Kol.DZ (cw cw_cw Lg_infix)
open Kol.Stat (tower lend rend KR KR_wd agr_iff decode_all tower_Xs lend_le rend_ge)
open Kol.FS (flip Lg_flip)
variable {A : ℕ → Set (ℤ → Bool)} {p L i j h m n s e t : ℕ} {W V g g' : List Bool} {c d : Bool}
  {y z : ℤ → Bool}

/-- Minimal subsystems of the hull of K with D(A (i+1)) = A i and period p. At a step that is not
free the exchanged next system is not contained in the hull. -/
structure Cycle (A : ℕ → Set (ℤ → Bool)) (p : ℕ) : Prop where
  min : ∀ i, MinSub (A i)
  sub : ∀ i, A i ⊆ FC.Yh
  der : ∀ i, DD '' A (i+1) = A i
  per : ∀ i, A (i+p) = A i
  pos : 0 < p
  out : ∀ i, flip (A (i+1)) ≠ A (i+1) → ¬ flip (A (i+1)) ⊆ FC.Yh

/-- Step i is free: the next system is invariant under exchange of the letters. -/
def Free (A : ℕ → Set (ℤ → Bool)) (i : ℕ) : Prop := flip (A (i+1)) = A (i+1)

/-- At locked steps the exchange of a word of length L or more never occurs in K. -/
def Long (A : ℕ → Set (ℤ → Bool)) (L : ℕ) : Prop :=
  ∀ i, ¬ Free A i → ∀ v ∈ Lg (A (i+1)), L ≤ v.length → ¬ Tgt.IsFactor (cw v)

lemma Long.mono (H : Long A L) (h : L ≤ m) : Long A m := fun i f v hv l => H i f v hv (h.trans l)

lemma Cycle.mod (C : Cycle A p) (i : ℕ) : A (i%p) = A i := by
  have (r q : ℕ) : A (r+p*q) = A r := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,C.per,ih]
  rw [← this (i%p) (i/p),Nat.mod_add_div]

lemma Cycle.free_mod (C : Cycle A p) (i : ℕ) : Free A (i%p) ↔ Free A i := by
  unfold Free
  rw [← C.mod (i%p+1),← C.mod (i+1),Nat.mod_add_mod]

/-- The cycle started at a later phase. -/
lemma Cycle.shift (C : Cycle A p) (r : ℕ) : Cycle (fun i => A (r+i)) p where
  min i := C.min _
  sub i := C.sub _
  der i := C.der (r+i)
  per i := by rw [← Nat.add_assoc]; exact C.per (r+i)
  pos := C.pos
  out i := C.out (r+i)

theorem Cycle.exists_long (C : Cycle A p) : ∃ L, Long A L := by
  have one (i : ℕ) : ∃ m, ¬ Free A i → ∀ v ∈ Lg (A (i+1)), m ≤ v.length →
      ¬ Tgt.IsFactor (cw v) := by
    by_cases f : Free A i
    · exact ⟨0,fun t => absurd f t⟩
    · obtain ⟨m,hm⟩ := FS.apart (C.min (i+1)) (C.out i f)
      exact ⟨m,fun _ => hm⟩
  choose f hf using one
  refine ⟨(Finset.range p).sup f,fun i t v hv l => ?_⟩
  have l := (Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.mod_lt i C.pos))).trans l
  refine hf (i%p) (fun q => t ((C.free_mod i).1 q)) v ?_ l
  rwa [← C.mod (i%p+1),Nat.mod_add_mod,C.mod]

lemma Cycle.noTri (C : Cycle A p) (hy : y ∈ A i) : NoTri y :=
  TT.noTri_of_mem_Xs (OM.Yh_sub_Xs (C.sub i hy))

lemma Cycle.factor (C : Cycle A p) (h : W ∈ Lg (A i)) : Tgt.IsFactor W := by
  obtain ⟨x,hx,a,e⟩ := h
  rw [← e]
  exact DZ.mem_Yh_iff.1 (C.sub i hx) _ _

lemma cw_E (c : Bool) (W : List Bool) : cw (E c W) = E (!c) W := by rw [cw,← E_not_map]

/-- Every word of A i has an expansion in A (i+1). -/
lemma Cycle.some (C : Cycle A p) (h : W ∈ Lg (A i)) : ∃ c, E c W ∈ Lg (A (i+1)) := by
  rw [← C.der i] at h
  obtain ⟨c,hc⟩ := (DZ.Lg_DD (fun x hx => C.noTri hx) (C.min (i+1)).inv).1 h
  exact ⟨c,Lg_infix (FS.E_in_Fr c _) hc⟩

lemma Cycle.other (f : Free A i) (h : E c W ∈ Lg (A (i+1))) (d) : E d W ∈ Lg (A (i+1)) := by
  by_cases q : d = c
  · exact q ▸ h
  · rw [← f,Lg_flip,cw_E,show (!d) = c by revert q; cases c <;> cases d <;> simp]
    exact h

lemma Cycle.unique (C : Cycle A p) (H : Long A L) (l : L ≤ W.length) (f : ¬ Free A i)
    (h : E c W ∈ Lg (A (i+1))) (h' : E d W ∈ Lg (A (i+1))) : c = d := by
  by_contra q
  refine H i f _ h (l.trans (FS.le_length_E _ _)) ?_
  rw [cw_E,show (!c) = d by revert q; cases c <;> cases d <;> simp]
  exact C.factor h'

/-- The occurrences in K follow the cycle. -/
lemma Cycle.follow (C : Cycle A p) (H : Long A L) (l : s+L ≤ e) (h : seg s e ∈ Lg (A i)) :
    seg (P s) (P e) ∈ Lg (A (i+1)) := by
  have se : s ≤ e := by omega
  obtain ⟨c,hc⟩ := C.some h
  rw [← E_seg se]
  by_cases f : Free A i
  · exact Cycle.other f hc _
  · by_cases q : c = s.bodd
    · exact q ▸ hc
    · refine absurd ?_ (H i f _ hc (le_trans ?_ (FS.le_length_E _ _)))
      · rw [cw_E,show (!c) = s.bodd by revert q; cases c <;> cases s.bodd <;> simp,E_seg se]
        exact FS.factor_seg _ _ (P_mono se)
      · rw [length_seg]; omega

lemma Cycle.follows (C : Cycle A p) (H : Long A L) (l : s+L ≤ e) (h : seg s e ∈ Lg (A i)) (n) :
    P^[n] s+L ≤ P^[n] e ∧ seg (P^[n] s) (P^[n] e) ∈ Lg (A (i+n)) := by
  induction n with
  | zero => exact ⟨l,h⟩
  | succ n ih =>
    simp only [iterate_succ_apply']
    have := FS.P_step_ge (show P^[n] s ≤ P^[n] e by omega)
    exact ⟨by omega,C.follow H ih.1 ih.2⟩

/-! ### Legal branches -/

/-- The colours g can be used for successive expansions of W, started in A i. -/
def Leg (A : ℕ → Set (ℤ → Bool)) : ℕ → List Bool → List Bool → Prop
  | _, [], _ => True
  | i, c::g, W => E c W ∈ Lg (A (i+1)) ∧ Leg A (i+1) g (E c W)

lemma leg_append : Leg A i (g++g') W ↔ Leg A i g W ∧ Leg A (i+g.length) g' (Wf W g) := by
  induction g generalizing i W with
  | nil => simp [Leg,Wf]
  | cons c g ih =>
    rw [cons_append,Leg,Leg,ih,Wf,length_cons,show i+(g.length+1) = i+1+g.length by omega,and_assoc]

lemma leg_snoc : Leg A i (g++[c]) W ↔ Leg A i g W ∧ E c (Wf W g) ∈ Lg (A (i+g.length+1)) := by
  rw [leg_append]; simp [Leg]

lemma leg_mem (h : W ∈ Lg (A i)) (l : Leg A i g W) : Wf W g ∈ Lg (A (i+g.length)) := by
  induction g generalizing i W with
  | nil => exact h
  | cons c g ih =>
    rw [Wf,length_cons,show i+(g.length+1) = i+1+g.length by omega]
    exact ih l.1 l.2

lemma le_length_Wf (W g : List Bool) : W.length ≤ (Wf W g).length := by
  induction g generalizing W with
  | nil => exact le_rfl
  | cons c g ih => exact (FS.le_length_E c W).trans (ih _)

lemma Wf_snoc (W g : List Bool) (c) : Wf W (g++[c]) = E c (Wf W g) := by
  induction g generalizing W with
  | nil => rfl
  | cons d g ih => exact ih _

/-- At a free step both bits continue a legal branch. -/
lemma Cycle.leg_free (C : Cycle A p) (h : W ∈ Lg (A i)) (l : Leg A i g W) (f : Free A (i+g.length))
    (c) : Leg A i (g++[c]) W := by
  obtain ⟨d,hd⟩ := C.some (leg_mem h l)
  exact leg_snoc.2 ⟨l,Cycle.other f hd c⟩

/-- At a locked step exactly one bit does. -/
lemma Cycle.leg_locked (C : Cycle A p) (H : Long A L) (k : L ≤ W.length) (h : W ∈ Lg (A i))
    (l : Leg A i g W) (f : ¬ Free A (i+g.length)) : ∃! c, Leg A i (g++[c]) W := by
  obtain ⟨d,hd⟩ := C.some (leg_mem h l)
  exact ⟨d,leg_snoc.2 ⟨l,hd⟩,fun c hc =>
    C.unique H (k.trans (le_length_Wf _ _)) f (leg_snoc.1 hc).2 hd⟩

/-- The bits of an actual occurrence are legal. -/
lemma Cycle.leg_phs (C : Cycle A p) (H : Long A L) (l : s+L ≤ e) (h : seg s e ∈ Lg (A i)) (n) :
    Leg A i (phs n s) (seg s e) := by
  induction n generalizing i s e with
  | zero => exact trivial
  | succ n ih =>
    have := C.follows H l h 1
    rw [phs_succ,Leg,E_seg (by omega)]
    exact ⟨this.2,ih this.1 this.2⟩

lemma phs_snoc (n x : ℕ) : phs (n+1) x = phs n x++[(P^[n] x).bodd] := by
  simp [phs,range_succ]

/-- Two occurrences of a long word of A i whose columns first differ at t: the step i+t is free. -/
theorem Cycle.first_difference (C : Cycle A p) (H : Long A L) (k : L ≤ W.length) (h : W ∈ Lg (A i))
    {u v : ℕ} (hu : seg u (u+W.length) = W) (hv : seg v (v+W.length) = W)
    (a : phs t u = phs t v) (b : (P^[t] u).bodd ≠ (P^[t] v).bodd) : Free A (i+t) := by
  by_contra f
  have lu := C.leg_phs H (s := u) (e := u+W.length) (i := i) (by omega) (hu.symm ▸ h) (t+1)
  have lv := C.leg_phs H (s := v) (e := v+W.length) (i := i) (by omega) (hv.symm ▸ h) (t+1)
  rw [hu,phs_snoc] at lu
  rw [hv,phs_snoc,← a] at lv
  have f' : ¬ Free A (i+(phs t u).length) := by rwa [length_phs]
  exact b ((C.leg_locked H k h (leg_snoc.1 lu).1 f').unique lu lv)

/-! ### Lifting points along a legal branch -/

lemma Cycle.lift (C : Cycle A p) (H : Long A L) (hz : z ∈ A i) (hW : wd z 0 W.length = W)
    (k : L ≤ W.length) (h : E c W ∈ Lg (A (i+1))) :
    lf c z ∈ A (i+1) ∧ wd (lf c z) 0 (E c W).length = E c W := by
  have word (d) : wd (lf d z) 0 (E d W).length = E d W := by
    have X := OM.Yh_sub_Xs (C.sub i hz)
    have e := TT.wd_rs (Stat.lnt X d) (Stat.l0 X d) W.length
    rw [Stat.lc X,Dz_lf X,hW] at e
    have e2 := congrArg List.length e
    rw [length_wd] at e2
    rw [← e2,e]
  refine ⟨?_,word c⟩
  have m := hz
  rw [← C.der i] at m
  obtain ⟨x,hx,e⟩ := m
  have N := C.noTri hx
  have q : hd x ∈ A (i+1) := (inv_all (C.min (i+1)).inv _ _).2 hx
  have q' : lf (hd x 0) z = hd x := by
    rw [← e]
    exact lf_Dz ⟨OM.Yh_sub_Xs (C.sub _ q),isRS_hd N,rfl⟩
  by_cases f : Free A i
  · by_cases r : c = hd x 0
    · rwa [r,q']
    · have g : flip (A (i+1)) = A (i+1) := f
      rw [← g]
      change OM.cpl (lf c z) ∈ A (i+1)
      rw [Stat.lf_cpl (OM.Yh_sub_Xs (C.sub i hz)),
        show (!c) = hd x 0 by revert r; cases c <;> cases hd x 0 <;> simp,q']
      exact q
  · have w : E (hd x 0) W ∈ Lg (A (i+1)) := by
      refine ⟨hd x,q,0,?_⟩
      have := word (hd x 0)
      rwa [q'] at this
    rwa [C.unique H k f h w,q']

lemma Cycle.tower_mem (C : Cycle A p) (H : Long A L) (hy : y ∈ A i) (hW : wd y 0 W.length = W)
    (k : L ≤ W.length) (l : Leg A i g W) (t) (ht : t ≤ g.length) :
    tower (fun j => g.getD j false) y t ∈ A (i+t) ∧
      wd (tower (fun j => g.getD j false) y t) 0 (Wf W (g.take t)).length = Wf W (g.take t) := by
  induction t with
  | zero => exact ⟨hy,hW⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have e : g.take (t+1) = g.take t++[g.getD t false] := by
      rw [take_succ_eq_append_getElem (by omega),getD_eq_getElem _ _ (by omega)]
    have l' : Leg A i (g.take t++[g.getD t false]) W := by
      rw [← e]
      rw [← take_append_drop (t+1) g] at l
      exact (leg_append.1 l).1
    have n := (leg_snoc.1 l').2
    rw [length_take,min_eq_left (by omega)] at n
    rw [e,Wf_snoc]
    exact C.lift H a b (k.trans (le_length_Wf _ _)) n

/-- **Bounded gaps.** In every sufficiently long block of K that is a word of A i, each word W of
A i occurs with each legal list of bits. -/
theorem Cycle.supply (C : Cycle A p) (H : Long A L) (k : L ≤ W.length) (h : W ∈ Lg (A i))
    (l : Leg A i g W) : ∃ G, ∀ s e, 1 ≤ s → s+G ≤ e → seg s e ∈ Lg (A i) →
      ∃ v ≥ s, v+W.length ≤ e ∧ seg v (v+W.length) = W ∧ phs g.length v = g := by
  obtain ⟨x,hx,a,e⟩ := h
  set y := zsh a x with hy
  have yA : y ∈ A i := (inv_all (C.min i).inv _ _).2 hx
  have yW : wd y 0 W.length = W := by rw [hy,wd_zsh,zero_add]; exact e
  have X := OM.Yh_sub_Xs (C.sub i yA)
  let f : ℕ → Bool := fun j => g.getD j false
  obtain ⟨zA,-⟩ := C.tower_mem H yA yW k l g.length le_rfl
  obtain ⟨r,hr⟩ : ∃ r : ℕ, lend f y 0 g.length = -(r:ℤ) :=
    ⟨(lend f y 0 g.length).natAbs,by have := lend_le (g := f) X le_rfl g.length; omega⟩
  obtain ⟨u,hu⟩ : ∃ u : ℕ, rend f y W.length g.length = u :=
    ⟨(rend f y W.length g.length).natAbs,by
      have := rend_ge (g := f) X (Int.natCast_nonneg W.length) g.length; omega⟩
  let U := wd (tower f y g.length) (-(r:ℤ)) (r+u)
  have UA : U ∈ Lg (A (i+g.length)) := wd_mem_Lg zA _ _
  obtain ⟨g₀,hg⟩ := FS.syndetic (C.min _) UA
  refine ⟨W.length+(L+g₀),fun s e s1 se hs => ?_⟩
  obtain ⟨q,m⟩ := C.follows H (s := s) (e := e-W.length) (i := i) (by omega)
    (Lg_infix (FS.seg_infix le_rfl (by omega) (by omega)) hs) g.length
  have big : e-W.length-s ≤ P^[g.length] (e-W.length)-P^[g.length] s := by
    have (n : ℕ) : P^[n] s+(e-W.length-s) ≤ P^[n] (e-W.length) := by
      induction n with
      | zero => simp only [iterate_zero,id]; omega
      | succ n ih =>
        simp only [iterate_succ_apply']
        have := FS.P_step_ge (show P^[n] s ≤ P^[n] (e-W.length) by omega)
        omega
    have := this g.length
    omega
  obtain ⟨b,b1,b2,b3⟩ := FS.occ_of_infix (by omega) (hg _ m (by rw [length_seg]; omega))
  have Ul : U.length = r+u := length_wd _ _ _
  rw [Ul] at b2 b3
  have mono := (strictMono_nat_of_lt_succ P_lt_succ).iterate g.length
  have K : wd (tower f y g.length) (-(r:ℤ)) (r+u) = wd (KR (b+r)) (-(r:ℤ)) (r+u) := by
    rw [KR_wd (t := b) (by push_cast; ring),b3]
  have K := agr_iff.2 K
  rw [show -(r:ℤ)+((r+u:ℕ):ℤ) = u by push_cast; ring,← hr,← hu] at K
  have lt : P^[g.length] (s-1) < P^[g.length] s := mono (by omega)
  obtain ⟨v,v1,v2,v3,v4⟩ := decode_all (N := s-1) X le_rfl (Int.natCast_nonneg W.length)
    (by omega) K
  have v5 : v ≤ e-W.length := mono.le_iff_le.1 (by rw [v2]; omega)
  refine ⟨v,by omega,by omega,?_,?_⟩
  · have w : wd y 0 W.length = wd (KR v) 0 W.length := agr_iff.1 (by rwa [zero_add])
    rw [← KR_wd (a := 0) (x := v) (zero_add _).symm,← w,yW]
  · refine List.ext_getElem (length_phs _ _) fun j j1 j2 => ?_
    have := v3 j j2
    simp only [phs,getElem_map,getElem_range]
    rw [this]
    exact getD_eq_getElem _ _ j2

/-- One bound for all words of length n, all legal lists of length h and all phases. -/
theorem Cycle.supply_all (C : Cycle A p) (H : Long A L) (k : L ≤ n) (h : ℕ) :
    ∃ G, ∀ i W g, W.length = n → g.length = h → W ∈ Lg (A i) → Leg A i g W →
      ∀ s e, 1 ≤ s → s+G ≤ e → seg s e ∈ Lg (A i) →
        ∃ v ≥ s, v+n ≤ e ∧ seg v (v+n) = W ∧ phs h v = g := by
  have one (q : ℕ × List Bool × List Bool) : ∃ G, q.2.1.length = n → q.2.2.length = h →
      q.2.1 ∈ Lg (A q.1) → Leg A q.1 q.2.2 q.2.1 → ∀ s e, 1 ≤ s → s+G ≤ e → seg s e ∈ Lg (A q.1) →
        ∃ v ≥ s, v+n ≤ e ∧ seg v (v+n) = q.2.1 ∧ phs h v = q.2.2 := by
    by_cases a : q.2.1.length = n ∧ q.2.2.length = h ∧ q.2.1 ∈ Lg (A q.1) ∧ Leg A q.1 q.2.2 q.2.1
    · obtain ⟨a,b,c,d⟩ := a
      obtain ⟨G,hG⟩ := C.supply H (a ▸ k) c d
      exact ⟨G,fun _ _ _ _ => by rwa [a,b] at hG⟩
    · exact ⟨0,fun a' b' c' d' => absurd ⟨a',b',c',d'⟩ a⟩
  choose f hf using one
  obtain ⟨G,hG⟩ := (((Set.finite_Iio p).prod ((List.finite_length_eq Bool n).prod
    (List.finite_length_eq Bool h))).image f).bddAbove
  have shift (i : ℕ) (g W : List Bool) : Leg A (i%p) g W ↔ Leg A i g W := by
    induction g generalizing i W with
    | nil => exact Iff.rfl
    | cons c g ih =>
      rw [Leg,Leg,← ih (i%p+1),← ih (i+1),← C.mod (i%p+1),← C.mod (i+1),Nat.mod_add_mod]
  refine ⟨G,fun i W g a b c d s e s1 se hs => ?_⟩
  have le : f (i%p,W,g) ≤ G := hG ⟨_,⟨Nat.mod_lt _ C.pos,a,b⟩,rfl⟩
  rw [← C.mod i] at c hs
  exact hf (i%p,W,g) a b c ((shift i g W).2 d) s e s1 (by omega) hs

end Kol.Stp
#print axioms Kol.Stp.Cycle.supply_all
#print axioms Kol.Stp.Cycle.first_difference
