import TailFreq

/-! The exact joint count (12c) in three-predecessors. -/
namespace Kol.TailTwo

def A : Letters := [false,false,true,true]
def B : Letters := [true,true,false,false]
def pair (v : Letters) := cnt A v + cnt B v

lemma step_pair (b x : Bool) (v : Letters) :
    pair (E b (x::v)) = pair (E (!b) v) + if [true,true] <+: x::v then 1 else 0 := by
  cases v with
  | nil => cases b <;> cases x <;> decide
  | cons y v =>
    have t : ∃ w, E b v = [] ∨ E b v = b::w := by
      cases v with
      | nil => exact ⟨[],Or.inl rfl⟩
      | cons z v =>
        cases z
        · exact ⟨E (!b) v,Or.inr rfl⟩
        · exact ⟨b::E (!b) v,Or.inr rfl⟩
    obtain ⟨w,h⟩ := t
    simp only [E,Bool.not_not]
    rcases h with h|h <;> rw [h] <;> cases b <;> cases x <;> cases y <;>
      simp [pair,A,B,val,cnt,List.cons_prefix_cons] <;> omega

theorem pair_E (b : Bool) (v : Letters) : pair (E b v) = cnt [true,true] v := by
  induction v generalizing b with
  | nil => rfl
  | cons x v ih => rw [step_pair,ih,cnt]

lemma twos_E (b : Bool) (v : Letters) :
    cnt [true,true] (E b v) + (v.length + (if b then 1 else 0))/2 = (E b v).count true := by
  induction v generalizing b with
  | nil => cases b <;> rfl
  | cons x v ih =>
    have q := ih (!b)
    have t : ∃ w, E (!b) v = [] ∨ E (!b) v = (!b)::w := by
      cases v with
      | nil => exact ⟨[],Or.inl rfl⟩
      | cons z v =>
        cases z
        · exact ⟨E b v,by simp [E,val]⟩
        · exact ⟨(!b)::E b v,by simp [E,val]⟩
    obtain ⟨w,h⟩ := t
    rw [E]
    rcases h with h|h <;> rw [h] at q ⊢ <;> cases b <;> cases x <;>
      simp [cnt,val,List.cons_prefix_cons] at q ⊢ <;> omega

theorem joint (r : ℕ) :
    pair (pre (P (P r))) + P r + r/2 = P (P r) := by
  have q := twos_E false (pre r)
  rw [E_pre,length_pre] at q
  have t : P (P r) = P r + (pre (P r)).count true := by
    change valsum _ = _
    rw [valsum_eq,length_pre]
  rw [← E_pre (P r),pair_E]
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at q
  omega

theorem single_two (n : ℕ) : cnt [true] (pre n) + n = P n := by
  have q (v : Letters) : cnt [true] v = v.count true := by
    induction v with
    | nil => rfl
    | cons x v ih => cases x <;> simp [cnt,ih,List.cons_prefix_cons]
  rw [q,P,valsum_eq,length_pre,add_comm]

#print axioms joint
#print axioms single_two
end Kol.TailTwo
