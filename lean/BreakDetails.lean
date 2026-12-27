import BreakAll

/-! The distinguished-cut construction and supporting growth and recurrence claims. -/
namespace Kol.Breaks
open Kol.Seeds Kol.DB Kol.ReturnGaps Kol.FirstStart

theorem marked (bits v : Word) (h : ℕ) (l : h ≤ v.length) (hv : Smooth v) :
    ∃ w, Smooth w ∧ ∀ a, seg a (a+w.length) = w →
      ∃ x, seg x (x+v.length) = v ∧ phs bits.length (x+h) = bits ∧
        (bits ≠ [] → 0 < x) := by
  induction bits generalizing v h with
  | nil => exact ⟨v,hv,fun a e => ⟨a,e,by simp [phs],by simp⟩⟩
  | cons b bits ih =>
    let c := b ^^ h.bodd
    let r := 1 + valsum (v.take h)
    have le : r ≤ (pad c v).length := by
      have p := valsum_append (v.take h) (v.drop h)
      rw [List.take_append_drop] at p
      unfold pad r
      simp only [List.length_append,List.length_cons,List.length_nil,length_E]
      omega
    obtain ⟨w,sw,p⟩ := ih _ _ le (smooth_pad hv c)
    refine ⟨w,sw,fun a t => ?_⟩
    obtain ⟨u,e,q,_⟩ := p a t
    let y := u+1+(E c v).length
    rw [show u+(pad c v).length = y+1 by unfold y; simp [pad]; omega] at e
    obtain ⟨x,hx,bit,f⟩ := decode (by unfold y; omega) e
    have pre : seg x (x+h) = v.take h := by
      simpa [f] using Dek.seg_sub (S := x) (x := 0) (y := h) (T := x+v.length) (by omega) (by omega)
    have m : P (x+h) = u+r := by
      rw [P_eq_add (Nat.le_add_right x h),pre,hx]
      unfold r; omega
    have k : (x+h).bodd = b := by
      rw [Nat.bodd_add,bit]
      unfold c; cases b <;> cases h.bodd <;> rfl
    refine ⟨x,f,by rw [List.length_cons,phs_succ,k,m,q],fun _ => ?_⟩
    by_contra! z
    rw [show x = 0 by omega,P_zero] at hx
    omega

lemma positive (h : Universal) (bits : Word) (ne : bits ≠ []) :
    ∃ x, 0 < x ∧ phs bits.length x = bits := by
  obtain ⟨w,s,p⟩ := marked bits [] 0 le_rfl (by simpa [pre] using smooth_pre 0)
  obtain ⟨a,t⟩ := h _ s
  obtain ⟨x,_,e,l⟩ := p a t
  exact ⟨x,l ne,e⟩

theorem four (h : Universal) (bits : Word) :
    ∃ x : Bool → Bool → ℕ, (∀ b c, 0 < x b c ∧
      phs (bits.length+2) (x b c) = bits ++ [b,c]) ∧
      (∀ b c d e, x b c = x d e → b = d ∧ c = e) ∧ ∃ b c, 3 < x b c := by
  have aux (b c : Bool) : ∃ x, 0 < x ∧ phs (bits.length+2) x = bits ++ [b,c] := by
    simpa using positive h (bits ++ [b,c]) (by simp)
  choose x q using aux
  have inj (b c d e : Bool) (t : x b c = x d e) : b = d ∧ c = e := by
    have f := (q b c).2
    rw [t,(q d e).2] at f
    simpa using f.symm
  refine ⟨x,q,inj,?_⟩
  by_contra! z
  have a := q false false
  have b := q false true
  have c := q true false
  have d := q true true
  have f := z false false
  have g := z false true
  have j := z true false
  have k := z true true
  have neq (u v s t : Bool) (n : ¬(u = s ∧ v = t)) : x u v ≠ x s t := mt (inj _ _ _ _) n
  have := neq false false false true (by decide)
  have := neq false false true false (by decide)
  have := neq false false true true (by decide)
  have := neq false true true false (by decide)
  have := neq false true true true (by decide)
  have := neq true false true true (by decide)
  omega

theorem gaps_grow (n i : ℕ) (hi : 3*n+2 ≤ i) : A (i+1)+n ≤ A (i+2) := by
  have p : 3+(i+1) ≤ A (i+1) := grows (by decide) _
  have q := PR.P_four (A (i+1))
  change A (i+1)+n ≤ left^[i+1+1] 3
  rw [Function.iterate_succ_apply']
  change A (i+1)+n ≤ P (A (i+1))-1
  omega

theorem base_words (c : Bool) : Often [c] ∧ Often [!c,c] := by
  have late (N : ℕ) : ∃ x, N+1 ≤ x ∧ x.bodd = c := by
    by_cases e : (N+1).bodd = c
    · exact ⟨_,le_rfl,e⟩
    exact ⟨N+1+1,by omega,by rw [Nat.bodd_succ]; revert e; cases (N+1).bodd <;> cases c <;> decide⟩
  constructor
  · intro N
    obtain ⟨x,l,b⟩ := late N
    exact ⟨P x,by have := le_P x; omega,by rw [show [c].length = 1 by rfl,seg_single,k_P,b]⟩
  · intro N
    obtain ⟨x,l,b⟩ := late N
    have := le_P x
    refine ⟨left x,by unfold left; omega,?_⟩
    rw [show left x + [!c,c].length = right x by unfold left right; simp; omega,
      padded_word (by omega) le_rfl,seg_self,b]
    rfl

#print axioms base_words
#print axioms marked
#print axioms four
#print axioms gaps_grow
end Kol.Breaks
