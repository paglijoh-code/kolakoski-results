import ChDepth

/-! finitely-many-subsystems, section 5: right-special words and records inside the cycle, the first
half of (5.9). -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX
variable {A : ℕ → Set (List Bool)} {p L i j m n r : ℕ} {c e : Bool} {b t u v w x z : List Bool}
variable (H : Chain A p L)
include H

/-- The run lengths of a right-special word form a right-special word one step down. -/
lemma Chain.rs_derive (h : RSp A (i+1) (x ++ E e w ++ [e ^^ w.length.bodd]))
    (hx : x = [!e] ∨ x = [] ∧ ∃ w', w = true :: w') : RSp A i w := by
  set q := e ^^ w.length.bodd with hq
  have Pq : Pd q w = (!e) :: (E e w ++ [q]) := by
    rw [Pd_eq,show (q ^^ w.length.bodd) = e by
      rw [hq]; cases e <;> cases w.length.bodd <;> rfl]
  have key (z : Bool) : w ++ [z == q] ∈ A i := by
    obtain ⟨a,b,k⟩ := H.ext _ _ (h z)
    obtain ⟨r,hr⟩ : ∃ r, a :: (x ++ E e w ++ [q] ++ [z] ++ [b]) = r ++ (Pd q w ++ [z,b]) := by
      rcases hx with rfl | ⟨rfl,w',rfl⟩
      · exact ⟨[a],by rw [Pq]; simp⟩
      · have nt : IG.NoTriple [a,e,e] := H.nt _ _ (H.inf _ _ _
          ⟨[],E (!e) w' ++ [q] ++ [z] ++ [b],by simp [E,val,replicate_succ]⟩ k)
        have : a = !e := by
          by_contra n
          exact nt.1 ⟨by revert n; cases a <;> cases e <;> simp,rfl⟩
        exact ⟨[],by rw [Pq,this]; simp⟩
    rw [hr] at k
    have k := H.inf _ _ _ (suffix_append _ _).isInfix k
    refine H.down (e := !q) ?_
    rw [Pd_snoc]
    by_cases zq : z = q
    · subst zq
      have nt : IG.NoTriple [q,q,b] := H.nt _ _ (H.inf _ _ _
        ⟨(!e) :: E e w,[],by rw [Pq]; simp⟩ k)
      have : b = !q := by
        by_contra n
        exact nt.1 ⟨rfl,by revert n; cases b <;> cases q <;> simp⟩
      rw [this] at k; simpa using k
    · have zq : z = !q := by revert zq; cases z <;> cases q <;> simp
      rw [zq] at k ⊢
      refine H.inf _ _ _ ⟨[],[b],?_⟩ k
      cases q <;> simp
  intro z
  have := key (z == q)
  rwa [show ((z == q) == q) = z by cases z <;> cases q <;> rfl] at this

/-- Section 7 of the note on the exponent, inside the cycle. -/
theorem Chain.rs_record : ∀ (N : ℕ) (i : ℕ) (v : List Bool), v.length = N → v ≠ [] → RSp A i v →
    ∃ q, ∃ t ∈ ([[true],[false],[true,false],[false,true]] : List (List Bool)),
      v <:+ Jt t q ∧ Mk q <:+ v ∧ (Mk q).length < v.length := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i v hN hv rs
  have nt : IG.NoTriple v := H.nt _ _ (H.inf _ _ _ (prefix_append _ _).isInfix (rs true))
  obtain ⟨x,w,c,e,hx⟩ := split_runs v hv nt fun r z e => by
    have k := rs z
    rw [e,append_assoc] at k
    exact (H.nt _ _ (H.inf _ _ _ (suffix_append _ _).isInfix k)).1 ⟨rfl,rfl⟩
  rcases eq_or_ne w [] with rfl | hw
  · refine ⟨[],v,?_,suffix_rfl,nil_suffix,length_pos_iff.2 hv⟩
    rcases hx with rfl | ⟨rfl,-⟩ <;> rw [e] <;> cases c <;> simp [E]
  have hx : x = [!c] ∨ x = [] ∧ ∃ w', w = true :: w' := by
    rcases hx with h | ⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,h'.resolve_left hw⟩
  have rw' : RSp A (i+p-1) w := by
    refine H.rs_derive (x := x) (e := c) ?_ hx
    have := H.pos
    rw [show i+p-1+1 = i+p by omega,← e]
    exact fun z => by rw [H.per]; exact rs z
  have lv : v.length = x.length+valsum w+1 := by
    rw [e]; simp only [length_append,length_E,length_singleton]
  have wl := length_le_valsum w
  obtain ⟨q',t,ht,h1,h2,h3⟩ := ih w.length (by omega) _ w rfl hw rw'
  set q := c ^^ w.length.bodd
  have cq : (q ^^ w.length.bodd) = c := by
    simp only [q]; cases c <;> cases w.length.bodd <;> rfl
  have sv : v <:+ Pd q w := by
    rw [Pd_eq,cq,e]
    rcases hx with rfl | ⟨rfl,-⟩
    · simp
    · exact ⟨[!c],by simp⟩
  have len : (Pd q (Mk q')).length < v.length := by
    rw [length_Pd,lv]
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
  exact ⟨q :: q',t,ht,sv.trans (Pd_suffix q h1),
    suffix_of_suffix_length_le (Pd_suffix q h2) sv len.le,len⟩

/-- (5.9), first half. -/
theorem Chain.diff_le (hn : 1 ≤ n) (i : ℕ) :
    (wn (A i) (n+1)).card ≤ (wn (A i) n).card+4*(short (Rs A) n).card := by
  classical
  set T := ([[true],[false],[true,false],[false,true]] : List (List Bool)).toFinset
  have cT : T.card = 4 := by decide
  set S := (wn (A i) n).filter (RSp A i)
  have c1 : S.card ≤ 4*(short (Rs A) n).card := by
    rw [← cT,← Finset.card_product]
    refine Finset.card_le_card_of_surjOn (fun q => (Jt q.1 q.2).drop ((Jt q.1 q.2).length-n)) ?_
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
    obtain ⟨l,o⟩ := mem_wn.1 h1
    obtain ⟨q,t,ht,s1,s2,s3⟩ := H.rs_record _ i v rfl (by rintro rfl; simp at l; omega) h2
    refine ⟨(t,q),Finset.mem_coe.2 (Finset.mem_product.2 ⟨List.mem_toFinset.2 ht,
      mem_short.2 ⟨⟨i,H.inf _ _ _ s2.isInfix o⟩,l ▸ s3⟩⟩),?_⟩
    change (Jt t q).drop ((Jt t q).length-n) = v
    rw [← l]; exact (suffix_iff_eq_drop.1 s1).symm
  refine (grow_le (S := wn (A i) n) (T := S) (fun w x => w ++ [x]) (fun u hu => ?_)
    fun w hw h => ?_).trans (Nat.add_le_add_left c1 _)
  · obtain ⟨l,o⟩ := mem_wn.1 hu
    rcases eq_nil_or_concat' u with rfl | ⟨w,z,rfl⟩
    · simp at l
    exact ⟨w,mem_wn.2 ⟨by simpa using l,H.inf _ _ _ (prefix_append _ _).isInfix o⟩,z,rfl⟩
  · exact Finset.mem_filter.2 ⟨hw,fun x => (mem_wn.1 (h x)).2⟩

end Kol.CH
#print axioms Kol.CH.Chain.diff_le
