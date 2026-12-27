import CxK
import CxCount
import KolakoskiCore.FCThmB

/-! complexity-exponent, Lemma 4.1 (section 7): right-special words of K and records. -/
namespace Kol.CX
open List Kol.ReturnGaps
variable {a b c g i j m n h L : ℕ} {e : Bool} {p q u v w x y : List Bool}

open Classical in
/-- The words of length n in a set of words. -/
noncomputable def wn (A : Set (List Bool)) (n : ℕ) : Finset (List Bool) :=
  (finite_length_eq Bool n).toFinset.filter (· ∈ A)

lemma mem_wn {A : Set (List Bool)} : w ∈ wn A n ↔ w.length = n ∧ w ∈ A := by simp [wn]

/-- The factors of K. -/
def LK : Set (List Bool) := {w | ∃ a, Occ w a}

/-- p_K(n). -/
noncomputable def pc (n : ℕ) : ℕ := (wn LK n).card

lemma occ_nt (o : Occ w a) : IG.NoTriple w := by
  have key : ∀ (w : List Bool) (a : ℕ), Occ w a → IG.NoTriple w := by
    intro w
    induction w with
    | nil => exact fun _ _ => trivial
    | cons z w ih =>
      intro a o
      obtain ⟨h1,h2⟩ := occ_cons.1 o
      have t := ih _ h2
      match w, h2, t with
      | [], _, _ => trivial
      | [_], _, _ => trivial
      | y :: x :: w, h2, t =>
        obtain ⟨h3,h4⟩ := occ_cons.1 h2
        have h5 := (occ_cons.1 h4).1
        refine ⟨fun e => ?_,t⟩
        rw [← h1,← h3,← h5] at e
        rcases FC.no_222 a with q | q | q <;> rcases no_111 a with r | r | r <;>
          rw [show a+1+1 = a+2 from rfl] at e <;> simp_all
  exact key w a o

/-- A word that does not end with a double letter is a possible single first letter, complete runs
and a last letter. -/
lemma split_runs : ∀ v : List Bool, v ≠ [] → IG.NoTriple v → (∀ r z, v ≠ r ++ [z,z]) →
    ∃ x w c, v = x ++ E c w ++ [c ^^ w.length.bodd] ∧
      (x = [!c] ∨ x = [] ∧ (w = [] ∨ ∃ w', w = true :: w'))
  | [], h, _, _ => absurd rfl h
  | [z], _, _, _ => ⟨[],[],z,by simp [E],Or.inr ⟨rfl,Or.inl rfl⟩⟩
  | y :: z :: v, _, nt, hr => by
    obtain ⟨x,w,c,e,h⟩ := split_runs (z :: v) (by simp) (BC.noTriple_tail nt) fun r t h =>
      hr (y :: r) t (by rw [h]; rfl)
    by_cases yz : y = z
    · subst yz
      rcases h with rfl | ⟨rfl,rfl | ⟨w',rfl⟩⟩
      · refine ⟨[],true :: w,!c,?_,Or.inr ⟨rfl,Or.inr ⟨w,rfl⟩⟩⟩
        have hy : y = !c := by simpa using congrArg head? e
        rw [e,hy]
        simp only [E,Bool.not_not,length_cons,Nat.bodd_succ]
        have : ((!c) ^^ !w.length.bodd) = (c ^^ w.length.bodd) := by
          cases c <;> cases w.length.bodd <;> rfl
        rw [this]; rfl
      · exact absurd (by rw [e]; simp [E] at e ⊢; exact e.1) (hr [] c)
      · exfalso
        simp only [E,nil_append] at e
        have e : y :: v = c :: c :: (E (!c) w' ++ [c ^^ (true :: w').length.bodd]) := by
          rw [e]; rfl
        rw [cons_eq_cons] at e
        rw [e.2,← e.1] at nt
        exact nt.1 ⟨rfl,rfl⟩
    · have yz : y = !z := by cases y <;> cases z <;> simp_all
      rcases h with rfl | ⟨rfl,h⟩
      · refine ⟨[c],false :: w,!c,?_,Or.inl (by simp)⟩
        have hz : z = !c := by simpa using congrArg head? e
        rw [e,yz,hz]
        simp only [E,Bool.not_not,length_cons,Nat.bodd_succ]
        have : ((!c) ^^ !w.length.bodd) = (c ^^ w.length.bodd) := by
          cases c <;> cases w.length.bodd <;> rfl
        rw [this]; rfl
      · refine ⟨[!c],w,c,?_,Or.inl rfl⟩
        have hz : z = c := by
          rcases h with rfl | ⟨w',rfl⟩
          · simpa [E] using congrArg head? e
          · simpa [E,val,replicate] using congrArg head? e
        rw [e,yz,hz]; rfl

/-- In K the complete runs start at a cut P(r). -/
lemma run_start (o : Occ (x ++ E e w ++ [e ^^ w.length.bodd]) a)
    (h : x = [!e] ∨ x = [] ∧ ∃ w', w = true :: w') :
    ∃ r, r.bodd = e ∧ Occ w r ∧ P (r+w.length) = a+x.length+valsum w := by
  obtain ⟨r,hr⟩ : ∃ r, P r = a+x.length := by
    rcases h with rfl | ⟨rfl,w',rfl⟩
    · have h1 : k a = !e := (occ_cons.1 (by simpa using o)).1
      have h2 : k (a+1) = e := by
        have h2 := (occ_cons.1 (show Occ ((!e) :: (E e w ++ [e ^^ w.length.bodd])) a by
          simpa using o)).2
        cases w with
        | nil => simpa [E] using (occ_cons.1 h2).1
        | cons z w =>
          obtain ⟨r,hr⟩ := DZ.Cy.E_cons_head e z w
          rw [hr] at h2; exact (occ_cons.1 h2).1
      obtain ⟨b,-,hb⟩ := boundary (a := a) (by rw [h1,h2]; cases e <;> simp)
      exact ⟨b,hb⟩
    · have o : Occ (e :: e :: (E (!e) w' ++ [e ^^ (true :: w').length.bodd])) a := o
      obtain ⟨h1,h2⟩ := occ_cons.1 o
      have h2 := (occ_cons.1 h2).1
      obtain ⟨c,l1,l2⟩ := exists_run a
      refine ⟨c,?_⟩
      rw [length_nil]
      by_contra ne
      have s := P_succ c
      have v : val (k c) ≤ 2 := by cases k c <;> decide
      have kc : k c = true := by
        by_contra q
        have q : k c = false := by simpa using q
        rw [q,show val false = 1 from rfl] at s; omega
      rw [kc,show val true = 2 from rfl] at s
      have a1 : a = P c+1 := by omega
      have a2 : a+1 = P (c+1) := by omega
      rw [a2,k_P,Nat.bodd_succ] at h2
      rw [a1,k_P_succ kc] at h1
      rw [h1] at h2; cases e <;> simp at h2
  have o : Occ (E e w ++ [e ^^ w.length.bodd]) (P r) := by
    rw [append_assoc] at o; rw [hr]; exact (occ_append.1 o).2
  have rb : r.bodd = e := by
    have : k (P r) = e := by
      cases w with
      | nil => simpa [E] using (occ_cons.1 o).1
      | cons z w =>
        obtain ⟨s,hs⟩ := DZ.Cy.E_cons_head e z w
        rw [hs] at o; exact (occ_cons.1 o).1
    rwa [k_P] at this
  subst rb
  obtain ⟨r1,r2⟩ := decode w r o
  exact ⟨r,rfl,r2,by rw [r1,hr]⟩

/-- v is right special in K. -/
def RS (v : List Bool) : Prop := ∀ z, v ++ [z] ∈ LK

/-- The list of complete runs of a right-special word is right special. -/
lemma rs_derive (h : ∀ z, x ++ E e w ++ [e ^^ w.length.bodd] ++ [z] ∈ LK)
    (hx : x = [!e] ∨ x = [] ∧ ∃ w', w = true :: w') : RS w := by
  have key (z : Bool) : w ++ [((e ^^ w.length.bodd) == z)] ∈ LK := by
    obtain ⟨a,o⟩ := h z
    obtain ⟨o1,o2⟩ := occ_append.1 o
    obtain ⟨r,rb,r1,r2⟩ := run_start o1 hx
    refine ⟨r,occ_append.2 ⟨r1,occ_cons.2 ⟨?_,by simp [Occ,seg_self]⟩⟩⟩
    have kz := (occ_cons.1 o2).1
    have l : a+(x ++ E e w ++ [e ^^ w.length.bodd]).length = P (r+w.length)+1 := by
      rw [r2]; simp only [length_append,length_E,length_singleton]; omega
    rw [l] at kz
    have rw' : (r+w.length).bodd = (e ^^ w.length.bodd) := by rw [Nat.bodd_add,rb]
    cases q : k (r+w.length) with
    | true =>
      rw [k_P_succ q,rw'] at kz
      rw [← kz]; simp
    | false =>
      have s : P (r+w.length+1) = P (r+w.length)+1 := by rw [P_succ,q]; rfl
      rw [← s,k_P,Nat.bodd_succ,rw'] at kz
      rw [← kz]; cases (e ^^ w.length.bodd) <;> rfl
  intro z
  have := key (!((e ^^ w.length.bodd) ^^ z))
  rwa [show ((e ^^ w.length.bodd) == !((e ^^ w.length.bodd) ^^ z)) = z by
    cases (e ^^ w.length.bodd) <;> cases z <;> rfl] at this

/-- The word J_{p₁}(⋯J_{p_k}(t)⋯). -/
def Jt (t : List Bool) : List Bool → List Bool
  | [] => t
  | e :: p => Pd e (Jt t p)

/-- J_e takes suffixes to suffixes. -/
lemma Pd_suffix (e : Bool) (h : u <:+ v) : Pd e u <:+ Pd e v := by
  obtain ⟨x,rfl⟩ := h
  have : At (x ++ u) x.length u := ⟨x,[],by simp,rfl⟩
  obtain ⟨r,t,h1,h2⟩ := this.pad e
  have l0 : ((x ++ u).length-x.length-u.length) = 0 := by rw [length_append]; omega
  rw [l0] at h1
  have h1 : Pd e (x ++ u) = r ++ Pd e u ++ t := by
    rw [h1]; cases e <;> rfl
  have l := congrArg length h1
  rw [length_Pd,length_append,length_append,length_Pd,h2,take_left,valsum_append] at l
  have : t = [] := length_eq_zero_iff.1 (by omega)
  rw [this,append_nil] at h1
  exact ⟨r,h1.symm⟩

/-- Section 7: each right-special word ends with a shorter word M(p) and is an ending of
J_{p₁}(⋯J_{p_k}(t)⋯) with t among 1, 2, 12, 21. -/
theorem rs_record : ∀ (N : ℕ) (v : List Bool), v.length = N → v ≠ [] → RS v →
    ∃ p, ∃ t ∈ ([[true],[false],[true,false],[false,true]] : List (List Bool)),
      v <:+ Jt t p ∧ Mk p <:+ v ∧ (Mk p).length < v.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro v hN hv rs
  have nt : IG.NoTriple v := by
    obtain ⟨a,o⟩ := rs true; exact occ_nt (occ_append.1 o).1
  obtain ⟨x,w,c,e,hx⟩ := split_runs v hv nt fun r z e => by
    obtain ⟨a,o⟩ := rs z
    rw [e,append_assoc] at o
    exact (occ_nt (occ_append.1 o).2).1 ⟨rfl,rfl⟩
  rcases eq_or_ne w [] with rfl | hw
  · refine ⟨[],v,?_,suffix_rfl,nil_suffix,length_pos_iff.2 hv⟩
    rcases hx with rfl | ⟨rfl,-⟩ <;> rw [e] <;> cases c <;> simp [E]
  have hx : x = [!c] ∨ x = [] ∧ ∃ w', w = true :: w' := by
    rcases hx with h | ⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,h'.resolve_left hw⟩
  have rw' : RS w := rs_derive (x := x) (e := c) (by rw [← e]; exact rs) hx
  have lv : v.length = x.length+valsum w+1 := by
    rw [e]; simp only [length_append,length_E,length_singleton]
  have wl := length_le_valsum w
  obtain ⟨p,t,ht,h1,h2,h3⟩ := ih w.length (by omega) w rfl hw rw'
  set q := c ^^ w.length.bodd
  have cq : (q ^^ w.length.bodd) = c := by
    simp only [q]; cases c <;> cases w.length.bodd <;> rfl
  have sv : v <:+ Pd q w := by
    rw [Pd_eq,cq,e]
    rcases hx with rfl | ⟨rfl,-⟩
    · simp
    · exact ⟨[!c],by simp⟩
  refine ⟨q :: p,t,ht,sv.trans (Pd_suffix q h1),?_,?_⟩
  · refine suffix_of_suffix_length_le (Pd_suffix q h2) sv ?_
    rw [show Mk (q :: p) = Pd q (Mk p) from rfl,length_Pd,lv]
    obtain ⟨z,hz⟩ := h2
    have vz := congrArg valsum hz
    have lz := congrArg length hz
    rw [valsum_append] at vz
    rw [length_append] at lz
    have := length_le_valsum z
    rcases hx with rfl | ⟨rfl,w',rfl⟩
    · rw [length_singleton]; omega
    · cases z with
      | nil => rw [length_nil] at lz; omega
      | cons y z =>
        rw [cons_append,cons_eq_cons] at hz
        rw [hz.1] at vz
        have : valsum (true :: z) = 2+valsum z := by simp [valsum,val]
        simp only [length_nil]; omega
  · rw [Mk,length_Pd,lv]
    obtain ⟨z,hz⟩ := h2
    have vz := congrArg valsum hz
    have lz := congrArg length hz
    rw [valsum_append] at vz
    rw [length_append] at lz
    have := length_le_valsum z
    rcases hx with rfl | ⟨rfl,w',rfl⟩
    · rw [length_singleton]; omega
    · cases z with
      | nil => rw [length_nil] at lz; omega
      | cons y z =>
        rw [cons_append,cons_eq_cons] at hz
        rw [hz.1] at vz
        have : valsum (true :: z) = 2+valsum z := by simp [valsum,val]
        rw [length_nil]; omega

lemma LK_ext (h : w ∈ LK) : ∃ z, w ++ [z] ∈ LK := by
  obtain ⟨a,o⟩ := h
  exact ⟨k (a+w.length),a,occ_append.2 ⟨o,occ_cons.2 ⟨rfl,by simp [Occ,seg_self]⟩⟩⟩

/-- Lemma 4.1: p_K(n+1) − p_K(n) ≤ 4·#{p : M(p) in K, |M(p)| < n}. -/
theorem right_special (hn : 1 ≤ n) :
    pc (n+1) ≤ pc n+4*(short {p | ∃ a, Occ (Mk p) a} n).card := by
  classical
  have choose (w : List Bool) : ∃ z, w ∈ LK → w ++ [z] ∈ LK := by
    by_cases h : w ∈ LK
    · obtain ⟨z,hz⟩ := LK_ext h; exact ⟨z,fun _ => hz⟩
    · exact ⟨true,fun q => absurd q h⟩
  choose f hf using choose
  set T := ([[true],[false],[true,false],[false,true]] : List (List Bool)).toFinset
  have cT : T.card = 4 := by decide
  set S := (wn LK n).filter RS
  have c1 : S.card ≤ 4*(short {p | ∃ a, Occ (Mk p) a} n).card := by
    rw [← cT,← Finset.card_product]
    refine Finset.card_le_card_of_surjOn (fun q => (Jt q.1 q.2).drop ((Jt q.1 q.2).length-n)) ?_
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    obtain ⟨l,a,o⟩ := mem_wn.1 h1
    obtain ⟨p,t,ht,s1,s2,s3⟩ := rs_record _ v rfl (by rintro rfl; simp at l; omega) h2
    refine ⟨(t,p),Finset.mem_coe.2 (Finset.mem_product.2 ⟨List.mem_toFinset.2 ht,
      mem_short.2 ⟨o.infix s2.isInfix,l ▸ s3⟩⟩),?_⟩
    change (Jt t p).drop ((Jt t p).length-n) = v
    rw [← l]; exact (suffix_iff_eq_drop.1 s1).symm
  have c2 : wn LK (n+1) ⊆ (wn LK n).image (fun w => w ++ [f w]) ∪ S.image fun w => w ++ [!f w] := by
    intro u hu
    obtain ⟨l,a,o⟩ := mem_wn.1 hu
    rcases eq_nil_or_concat' u with rfl | ⟨w,z,rfl⟩
    · simp at l
    have lw : w.length = n := by simpa using l
    have ow : w ∈ LK := ⟨a,(occ_append.1 o).1⟩
    have mw := mem_wn.2 ⟨lw,ow⟩
    by_cases q : z = f w
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨w,mw,by rw [q]⟩)
    · have q : z = !f w := by cases z <;> cases hh : f w <;> simp_all
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨w,Finset.mem_filter.2 ⟨mw,?_⟩,by rw [q]⟩)
      intro y
      by_cases r : y = f w
      · rw [r]; exact hf w ow
      · have r : y = z := by rw [q]; cases y <;> cases hh : f w <;> simp_all
        rw [r]; exact ⟨a,o⟩
  calc _ ≤ _ := Finset.card_le_card c2
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (wn LK n).card+S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ _ := Nat.add_le_add_left c1 _

end Kol.CX
#print axioms Kol.CX.right_special
