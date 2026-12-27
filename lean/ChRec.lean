import ChCount

/-! finitely-many-subsystems, section 5: steps 5 and 7, the records of the cycle against the splits. -/
namespace Kol.CH
open List Kol.ReturnGaps Kol.CX
variable {A : ℕ → Set (List Bool)} {p L i j m n r : ℕ} {c e : Bool} {b t u v w z : List Bool}

/-- The images of the block w at place r of z. -/
def hi (z w : List Bool) (r : ℕ) : List Bool → ℕ × List Bool
  | [] => (r,w)
  | c :: b => (valsum ((Jt z b).take (hi z w r b).1),
      Pd (c ^^ ((Jt z b).length-(hi z w r b).1-(hi z w r b).2.length).bodd) (hi z w r b).2)

lemma hi_at (h : At z r w) : ∀ b, At (Jt z b) (hi z w r b).1 (hi z w r b).2
  | [] => h
  | c :: b => (hi_at h b).pad c

lemma hi_len : ∀ b, w.length ≤ (hi z w r b).2.length
  | [] => le_rfl
  | c :: b => by
    have := hi_len b
    have := le_Pd (c ^^ ((Jt z b).length-(hi z w r b).1-(hi z w r b).2.length).bodd) (hi z w r b).2
    change _ ≤ (Pd _ _).length
    omega

/-- (5.7), injectivity, for histories of any lengths. -/
lemma hi_inj : ∀ b c, (hi z w r b).2 = (hi z w r c).2 → b = c
  | [], [], _ => rfl
  | [], c :: d, h => by
    have h1 := congrArg length h
    have := hi_len (z := z) (w := w) (r := r) d
    have := le_Pd (c ^^ ((Jt z d).length-(hi z w r d).1-(hi z w r d).2.length).bodd) (hi z w r d).2
    change w.length = (Pd _ _).length at h1
    omega
  | c :: d, [], h => by
    have h1 := congrArg length h
    have := hi_len (z := z) (w := w) (r := r) d
    have := le_Pd (c ^^ ((Jt z d).length-(hi z w r d).1-(hi z w r d).2.length).bodd) (hi z w r d).2
    change (Pd _ _).length = w.length at h1
    omega
  | a :: b, c :: d, h => by
    obtain ⟨h1,h2⟩ := Pd_inj h
    obtain rfl := hi_inj b d h2
    rw [show a = c by simpa using h1]

lemma Jt_Mk (v : List Bool) : ∀ b, Jt (Mk v) b = Mk (b ++ v)
  | [] => rfl
  | e :: b => by rw [Jt,Jt_Mk v b]; rfl

lemma le_Mk : ∀ v : List Bool, v.length ≤ (Mk v).length
  | [] => le_rfl
  | e :: v => by
    have := le_Mk v; have := le_Pd e (Mk v)
    change v.length+1 ≤ (Pd e (Mk v)).length; omega

lemma le_Jt (z : List Bool) : ∀ b, z.length ≤ (Jt z b).length
  | [] => le_rfl
  | e :: b => by
    have := le_Jt z b; have := le_Pd e (Jt z b)
    change _ ≤ (Pd e (Jt z b)).length; omega

/-- The set R* of the cycle. -/
def Rs (A : ℕ → Set (List Bool)) : Set (List Bool) := {z | ∃ i, Mk z ∈ A i}

variable (H : Chain A p L)
include H

lemma Chain.jt_down : ∀ b, Jt z b ∈ A (i+b.length) → z ∈ A i
  | [], h => h
  | _ :: b, h => Chain.jt_down b (H.down h)

/-- Step 5: the images of a split are splits. -/
lemma Chain.hi_split (h : At z r w) (s : Sp A i w) (l : L ≤ w.length) :
    ∀ b, Jt z b ∈ A (i+b.length) → Sp A (i+b.length) (hi z w r b).2
  | [], _ => s
  | c :: b, k => by
    refine H.sp_lift (Chain.hi_split h s l b (H.down k)) (l.trans (hi_len b)) ?_
    exact H.inf _ _ _ (hi_at h (c :: b)).infix k

lemma Chain.deep (k : ℕ) : ∃ z : List Bool, z.length = k ∧ Mk z ∈ A k := by
  induction k with
  | zero => exact ⟨[],rfl,H.nil 0⟩
  | succ k ih =>
    obtain ⟨z,l,h⟩ := ih
    obtain ⟨e,he⟩ := (H.lift k _).1 h
    exact ⟨e :: z,by simp [l],he⟩

lemma Chain.shift (a h : ℕ) : A (a%p+h) = A (a+h) := by
  rw [← H.per_mod (a%p+h),← H.per_mod (a+h),Nat.mod_add_mod]

theorem Chain.dict : Dict (Rs A) where
  anc e q := by
    rintro ⟨i,h⟩
    rw [← H.per i] at h
    have := H.pos
    rw [show i+p = i+p-1+1 by omega] at h
    exact ⟨_,H.down h⟩
  fac q s := by rintro ⟨i,h⟩ k; exact ⟨i,H.inf _ _ _ k h⟩
  all k := by obtain ⟨z,l,h⟩ := H.deep k; exact ⟨z,⟨k,h⟩,l⟩

lemma Chain.origin {J : ℕ} (hz : z ∈ Rs A) (l : J ≤ z.length) : ∃ b v i, z = b ++ v ∧
    v.length = J ∧ i < p ∧ Mk v ∈ A i ∧ Jt (Mk v) b ∈ A (i+b.length) := by
  obtain ⟨j,hj⟩ := hz
  set b := z.take (z.length-J)
  set v := z.drop (z.length-J)
  have e : z = b ++ v := (take_append_drop _ _).symm
  have k : Jt (Mk v) b ∈ A ((j+p*b.length-b.length)%p+b.length) := by
    have : b.length ≤ p*b.length := Nat.le_mul_of_pos_left _ H.pos
    rw [H.shift,Nat.sub_add_cancel (by omega),H.per_mul,Jt_Mk,← e]; exact hj
  exact ⟨b,v,_,e,by simp only [v,length_drop]; omega,Nat.mod_lt _ H.pos,H.jt_down b k,k⟩

/-- Step 7, second half, summed over the cycle. -/
theorem Chain.records (hj : Free A j) : ∃ C : ℕ, ∀ n,
    (short (Rs A) n).card ≤ C*∑ i ∈ Finset.range p, bn A i n := by
  classical
  choose w lw sw using fun i => H.split_long hj i L
  choose N hN using fun i => H.recur i (w i)
    (H.br_mem ((sw i true).suffix (suffix_cons _ _)))
  set J := ∑ i ∈ Finset.range p, N i with hJ
  have mark (v : List Bool) (i : ℕ) : ∃ r, v.length = J → i < p → Mk v ∈ A i → At (Mk v) r (w i) := by
    by_cases h : v.length = J ∧ i < p ∧ Mk v ∈ A i
    · have : N i ≤ J := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h.2.1)
      have := le_Mk v
      obtain ⟨x,y,e⟩ := hN i _ h.2.2 (by omega)
      exact ⟨x.length,fun _ _ _ => ⟨x,y,e.symm,rfl⟩⟩
    · exact ⟨0,fun a b c => absurd ⟨a,b,c⟩ h⟩
  choose r hr using mark
  set V := wn Set.univ J
  set C0 := ((Finset.range J).biUnion fun k => wn Set.univ k).card
  refine ⟨C0+V.card*p,fun n => ?_⟩
  set S := (Finset.range p).biUnion fun i => (Finset.range n).biUnion fun m => wn {w | Sp A i w} m
  set B := ∑ i ∈ Finset.range p, bn A i n
  have cS : S.card ≤ B := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    have := H.splits i n
    change ∑ m ∈ Finset.range n, sn A i m ≤ _
    omega
  have B1 : 1 ≤ B := (H.bn_pos 0 n).trans
    (Finset.single_le_sum (f := fun i => bn A i n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 H.pos))
  have c1 : ((short (Rs A) n).filter fun z => z.length < J).card ≤ C0 := by
    refine Finset.card_le_card fun z hz => ?_
    exact Finset.mem_biUnion.2 ⟨z.length,Finset.mem_range.2 (Finset.mem_filter.1 hz).2,
      mem_wn.2 ⟨rfl,trivial⟩⟩
  have c2 : ((short (Rs A) n).filter fun z => ¬ z.length < J).card ≤ (V ×ˢ Finset.range p ×ˢ S).card := by
    have ch (z : List Bool) : ∃ q : List Bool × ℕ × List Bool,
        z ∈ (short (Rs A) n).filter (fun z => ¬ z.length < J) → q ∈ V ×ˢ Finset.range p ×ˢ S ∧
          ∃ b, z = b ++ q.1 ∧ q.2.2 = (hi (Mk q.1) (w q.2.1) (r q.1 q.2.1) b).2 := by
      by_cases hz : z ∈ (short (Rs A) n).filter fun z => ¬ z.length < J
      · obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hz
        obtain ⟨h1,h3⟩ := mem_short.1 h1
        obtain ⟨b,v,i,e,lv,ip,mv,mb⟩ := H.origin h1 (not_lt.1 h2)
        have at' := hr v i lv ip mv
        have s := H.hi_split at' (sw i) (lw i) b mb
        have l := (hi_at at' b).le
        rw [Jt_Mk,← e] at l
        have s' : Sp A ((i+b.length)%p) (hi (Mk v) (w i) (r v i) b).2 := by
          have q := H.per_mod (i+b.length)
          intro x N
          obtain ⟨u,a1,a2,a3⟩ := s x N
          exact ⟨u,a1,a2,fun z => q ▸ a3 z⟩
        exact ⟨(v,i,(hi (Mk v) (w i) (r v i) b).2),fun _ =>
          ⟨Finset.mem_product.2 ⟨mem_wn.2 ⟨lv,trivial⟩,Finset.mem_product.2 ⟨Finset.mem_range.2 ip,
            Finset.mem_biUnion.2 ⟨_,Finset.mem_range.2 (Nat.mod_lt _ H.pos),
              Finset.mem_biUnion.2 ⟨(hi (Mk v) (w i) (r v i) b).2.length,
                Finset.mem_range.2 (by omega),mem_wn.2 ⟨rfl,s'⟩⟩⟩⟩⟩,b,e,rfl⟩⟩
      · exact ⟨([],0,[]),fun h => absurd h hz⟩
    choose f hf using ch
    refine Finset.card_le_card_of_injOn f (fun z hz => (hf z hz).1) fun z hz z' hz' h => ?_
    obtain ⟨-,b,e1,e2⟩ := hf z hz
    obtain ⟨-,b',e1',e2'⟩ := hf z' hz'
    rw [← h] at e1' e2'
    obtain rfl := hi_inj b b' (e2.symm.trans e2')
    rw [e1,e1']
  rw [Finset.card_product,Finset.card_product,Finset.card_range,← mul_assoc] at c2
  rw [← Finset.card_filter_add_card_filter_not (s := short (Rs A) n) (fun z => z.length < J),add_mul]
  exact Nat.add_le_add (c1.trans (Nat.le_mul_of_pos_right _ B1)) (c2.trans (Nat.mul_le_mul_left _ cS))

end Kol.CH
#print axioms Kol.CH.Chain.dict
#print axioms Kol.CH.Chain.records
