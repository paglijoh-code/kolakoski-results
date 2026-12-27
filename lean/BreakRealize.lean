import TailD

/-! Cut-three-breaks. Full occurrence gives every finite history arbitrarily late. -/
namespace Kol.Breaks
open Kol.Seeds Kol.DB Kol.Dek Kol.RO Kol.ReturnGaps

def pad (c : Bool) (v : Word) := [!c] ++ E c v ++ [c ^^ v.length.bodd]

lemma pad_E (c : Bool) (v : Word) : pad c v = E (!c) (false :: (v ++ [false])) := by
  rw [E,Bool.not_not,E_append]
  rfl

lemma derivative (c : Bool) (v : Word) : Dw (pad c v) = v := by
  rw [pad_E,Dw,rl_E,List.map_cons,List.map_append]
  change (dl (v.map val ++ [1])).map (· == 2) = v
  rw [dl_append (by decide : [1] ≠ [])]
  change (v.map val ++ []).map (· == 2) = v
  rw [List.append_nil,List.map_map]
  have f : (fun n => n == 2) ∘ val = id := by funext b; cases b <;> rfl
  rw [f,List.map_id]

lemma smooth_pad {v : Word} (h : Smooth v) (c : Bool) : Smooth (pad c v) := by
  intro n
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply,pad_E,rl_E]
    intro j hj
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    cases b <;> decide
  | succ n => rw [Function.iterate_succ_apply,derivative]; exact h n

lemma rev_pad (c : Bool) (v : Word) :
    (pad c v).reverse = pad (!(c ^^ v.length.bodd)) v.reverse := by
  simp only [pad,List.reverse_append,List.reverse_singleton,List.length_reverse,
    E_reverse,Bool.not_not,List.append_assoc]
  cases c <;> cases v.length.bodd <;> rfl

lemma change_head {c x y : Bool} {v w : Word} (h : pad c v = x::y::w) : x ≠ y := by
  cases v with
  | nil =>
    have t : [!c,c] = x::y::w := by cases c <;> exact h
    simp at t
    simp [t.1,← t.2.1]
  | cons a v =>
    cases a <;> simp [pad,E,val] at h <;> simp [h.1,← h.2.1]

lemma decode {v : Word} {c : Bool} {a b : ℕ} (ab : a+1 ≤ b)
    (eq : seg a (b+1) = pad c v) :
    ∃ x, P x = a+1 ∧ x.bodd = c ∧ seg x (x+v.length) = v := by
  have l : bd (a+1) := by
    rw [bd_iff (by omega),Nat.add_sub_cancel]
    apply change_head (c := c) (v := v) (w := seg (a+1+1) (b+1))
    rw [← eq,seg_cons (by omega),seg_cons (by omega)]
  have r : bd b := by
    rw [bd_iff (by omega),ne_comm]
    apply change_head (c := !(c ^^ v.length.bodd)) (v := v.reverse)
      (w := (seg a (b-1)).reverse)
    rw [← rev_pad,← eq,seg_snoc (by omega)]
    have t : seg a b = seg a (b-1) ++ [k (b-1)] := by
      rw [← seg_snoc (by omega),Nat.sub_add_cancel (by omega)]
    rw [t]; simp
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  have pos : 1 ≤ x := by
    by_contra! z
    rw [show x = 0 by omega,P_zero] at hx
    omega
  have xy := FC.P_le_iff.mp (show P x ≤ P y by omega)
  rw [show a = left x by unfold left; omega,show b+1 = right y by unfold right; omega,
    padded_word pos xy,pad] at eq
  obtain ⟨f,m,_⟩ := cancel eq
  have bit : x.bodd = c := by simpa using congrArg Bool.not f
  rw [bit] at m
  have word := MR.E_inj _ _ _ m
  have len := congrArg List.length word
  rw [length_seg] at len
  exact ⟨x,hx,bit,by rw [show x+v.length = y by omega,word]⟩

theorem prescribe (h : Universal) (bits : Word) (v : Word) (hv : Smooth v) (N : ℕ) :
    ∃ x, N ≤ x ∧ seg x (x+v.length) = v ∧ phs bits.length x = bits := by
  induction n : bits.length generalizing bits N v with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero n
    obtain ⟨a,e⟩ := h v hv
    obtain ⟨u,t,l,o,r⟩ := TailTwo.universal_recurrent h a _ (Nat.le_add_right _ _) N
    rw [e] at r
    have := congrArg List.length r
    rw [length_seg] at this
    exact ⟨u,l,by rwa [show u+v.length = t by omega],by simp [phs]⟩
  | succ n ih =>
    obtain ⟨c,bits,rfl⟩ := List.exists_cons_of_ne_nil (show bits ≠ [] by intro t; subst bits; contradiction)
    rename_i eN
    have size : bits.length = eN := Nat.succ.inj n
    obtain ⟨z,len,q⟩ := cr_surjective bits.length (!c) bits.length bits rfl
    have recZ : ∃ a, P N ≤ a ∧ seg a (a+(pad c v).length) = pad c v ∧
        phs bits.length a = z := by
      simpa only [size] using ih z _ (smooth_pad hv c) (P N) (len.trans size)
    obtain ⟨a,l,t,g⟩ := recZ
    obtain ⟨b,ab,e⟩ : ∃ b, a+1 ≤ b ∧ a+(pad c v).length = b+1 := by
      refine ⟨a+1+(E c v).length,by omega,?_⟩
      simp [pad]; omega
    rw [e] at t
    obtain ⟨x,hx,bit,word⟩ := decode ab t
    have ka : k a = !c := by
      have u := congrArg List.head? t
      rw [FC.seg_head (by omega)] at u
      exact Option.some.inj u
    rw [← g,← ka,cr_phs] at q
    exact ⟨x,FC.P_le_iff.mp (by omega),word,by rw [← size,phs_succ,bit,hx,q]⟩
#print axioms prescribe
end Kol.Breaks
