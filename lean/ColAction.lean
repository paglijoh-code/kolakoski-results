import ColGroup

namespace Kol.Columns.Packed

lemma small {s : Word} (h : s.length = 5) : code s < 32 := by
  simpa [h] using bound s

lemma perm_lt (z : ℕ) : perm z < 256 := Nat.mod_lt _ (by decide)
lemma dest (i : ℕ) {g : ℕ} (h : g < 256) : dst (pack i g) = i := by
  unfold dst pack; omega
lemma rest (i : ℕ) {g : ℕ} (h : g < 256) : perm (pack i g) = g := by
  unfold perm pack; omega

def edge (w : Word) (c : Bool) := get (transitions w.length) (2*code w+c.toNat)

lemma next (b c : Bool) (w : Word) :
    edge (b::w) c =
      let u := edge w b
      if c then
        let v := get (transitions w.length) (2*dst u+b.toNat)
        pack (2*dst v+(!b).toNat) (mul (perm u) (perm v))
      else pack (2*dst u+(!b).toNat) (perm u) := by
  have r := bound (b::w)
  rw [List.length_cons] at r
  have l : 2*code (b::w)+c.toNat < 2^(w.length+2) := by
    rw [pow_succ]; cases c <;> simp <;> omega
  unfold edge
  rw [List.length_cons,transitions,arr,get,entry _ l,Option.getD_some]
  have j : (2*code (b::w)+c.toNat)/2 = code (b::w) := half c _
  have z : (2*code (b::w)+c.toNat)%2 = c.toNat := by cases c <;> simp
  have t : code (b::w)%2 = b.toNat := by cases b <;> simp [code]
  simp only [grow,j,z,t]
  cases c <;> cases b <;> simp [code]

theorem edge_ok (w : Word) (c : Bool) (s : Word) (hs : s.length = 5) :
    ∃ u v : Word, u.length = w.length ∧ v.length = 5 ∧ Bf [c] (w ++ s) = u ++ v ∧
      dst (edge w c) = code u ∧ act (perm (edge w c)) (code s) = code v := by
  generalize e : w.length = n
  induction n generalizing w c s with
  | zero =>
    simp at e
    subst w
    refine ⟨[],Bf [c] s,rfl,by rw [Bf_length,hs],rfl,by cases c <;> rfl,?_⟩
    have h := tests.1 _ (small hs)
    have t := tab_ok s c
    rw [hs] at t
    cases c
    · change act 1 (code s) = _
      rw [h.2.1,get]
      simpa using congrArg (fun z : Option ℕ => z.getD 0) t
    · change act 2 (code s) = _
      rw [h.2.2,get]
      simpa using congrArg (fun z : Option ℕ => z.getD 0) t
  | succ n ih =>
    cases w with
    | nil => simp at e
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      obtain ⟨u,v,l,m,f,d,p⟩ := ih w b s hs e
      cases c
      · refine ⟨(!b)::u,v,by simp [l],m,?_,?_,?_⟩
        · rw [List.cons_append,crossOne,f]; rfl
        · rw [next]; exact (dest _ (perm_lt _)).trans (by rw [d,code])
        · rw [next]; simpa only [Bool.false_eq_true,ite_false,rest _ (perm_lt _)] using p
      · obtain ⟨r,t,g,h,j,k,q⟩ := ih u b v m l
        have a : get (transitions w.length) (2*dst (edge w b)+b.toNat) = edge u b := by
          rw [d]; unfold edge; rw [l,e]
        refine ⟨(!b)::r,t,by simp [g],h,?_,?_,?_⟩
        · simp only [List.cons_append,crossOne,ite_true,f,j]
        · simp only [next,ite_true,a,dest _ (mul_lt (perm_lt _) (perm_lt _)),k,code]
        · simp only [next,ite_true,a,rest _ (mul_lt (perm_lt _) (perm_lt _)),
            apply_mul (perm_lt _) (perm_lt _) (small hs),p,q]

#print axioms edge_ok
end Kol.Columns.Packed
