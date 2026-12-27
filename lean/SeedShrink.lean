import SeedPositive

/-! Shrink two exactly marked copies together, preserving strict order. -/
namespace Kol.Seeds
open Kol.ReturnPads Kol.ReturnGaps Kol.RO Kol.FC

def Twice (a b : ℕ) := ∃ d, ∀ n, Shift n a b d

variable {x y a b u v d : ℕ}

lemma Twice.inner (h : Twice a b) (l : a ≤ x) (o : x ≤ y) (r : y ≤ b) : Twice x y := by
  obtain ⟨d,p⟩ := h
  exact ⟨d,fun n => (p n).inner l o r⟩

lemma Twice.pad (h : Twice a b) (ha : 1 ≤ a) (ab : a ≤ b) : Twice (left a) (right b) := by
  obtain ⟨d,p⟩ := h
  have hd := (p 0).pos
  have q : Full false a b (a+d) (b+d) := fun i => ⟨(p i).eq.symm,(p i).bits.symm⟩
  have z : Full false (left a) (right b) (left (a+d)) (right (b+d)) :=
    fun i => (q (i+1)).pad ha ab (by omega) (by omega)
  have w := z.width
  have lp := ha.trans (le_P a)
  have inc := P_lt_iff.mpr (show a < a+d by omega)
  have l : left a < left (a+d) := by unfold left; omega
  have o := iter_order ab 1
  have o' := iter_order (show a+d ≤ b+d by omega) 1
  simp only [Function.iterate_one] at o o'
  refine ⟨left (a+d)-left a,fun n => ⟨by omega,?_,?_⟩⟩
  · rw [show left a+(left (a+d)-left a) = left (a+d) by omega,
        show right b+(left (a+d)-left a) = right (b+d) by omega]
    exact (z n).word.symm
  · rw [Nat.add_sub_of_le l.le]
    exact (z n).hist.symm

lemma Twice.decode (h : Twice (left a) (right b)) (ha : 1 ≤ a) (ab : a ≤ b) : Twice a b := by
  obtain ⟨d,p⟩ := h
  have lo : left a < P a := Nat.sub_lt (ha.trans (le_P a)) (by decide)
  obtain ⟨e,_,pe,_⟩ := ReturnPads.decode (p 0) ha ab lo (Nat.lt_succ_self _)
  refine ⟨e,fun n => ?_⟩
  obtain ⟨f,q,pf,_⟩ := ReturnPads.decode (p n) ha ab lo (Nat.lt_succ_self _)
  have := P_inj (pf.trans pe.symm)
  rw [show e = f by omega]
  exact ⟨q.pos,q.eq,by simpa only [take_phs (Nat.le_succ n)] using congrArg (List.take n) q.bits⟩

lemma Twice.before (h : Twice x y) (hx : 1 ≤ x) (wide : x+2 ≤ y)
    (dbl : k (x+1) = k x) : Twice (x-1) y := by
  obtain ⟨d,p⟩ := h
  have e := (p 0).letter (x := x) le_rfl (by omega)
  have f := (p 0).letter (x := x+1) (by omega) (by omega)
  have neq (i : ℕ) (hi : 1 ≤ i) (t : k (i+1) = k i) : k (i-1) ≠ k i := by
    intro eq
    have z := no3 (i-1) (by rwa [Nat.sub_add_cancel hi])
    rw [Nat.sub_add_cancel hi,show i-1+2 = i+1 by omega] at z
    exact z t
  have a := neq x hx dbl
  have b := neq (x+d) (by omega) (by rw [show x+d+1=x+1+d by omega,← f,← e,dbl])
  rw [← e,show x+d-1=x-1+d by omega] at b
  have same : k (x-1) = k (x-1+d) := by
    revert a b
    cases k (x-1) <;> cases k (x-1+d) <;> cases k x <;> decide
  refine ⟨d,fun i => ⟨(p i).pos,?_,?_⟩⟩
  · rw [seg_cons (by omega),seg_cons (show x-1+d < y+d by omega),same,Nat.sub_add_cancel hx,
      show x-1+d+1=x+d by omega,(p i).eq]
  · apply (Dek.phs_step_iff same).mp
    rw [Nat.sub_add_cancel hx,show x-1+d+1=x+d by omega,(p i).bits]

lemma Twice.after (h : Twice x y) (wide : x+2 ≤ y)
    (dbl : k (y-2) = k (y-1)) : Twice x (y+1) := by
  obtain ⟨d,p⟩ := h
  have e := (p 0).letter (x := y-1) (by omega) (by omega)
  have f := (p 0).letter (x := y-2) (by omega) (by omega)
  have neq (i : ℕ) (hi : 2 ≤ i) (t : k (i-2) = k (i-1)) : k i ≠ k (i-1) := by
    have z := no3 (i-2) (by rwa [show i-2+1=i-1 by omega])
    rwa [show i-2+2=i by omega,show i-2+1=i-1 by omega] at z
  have a := neq y (by omega) dbl
  have b := neq (y+d) (by omega) (by
    rw [show y+d-1=y-1+d by omega,show y+d-2=y-2+d by omega,← e,← f,dbl])
  rw [show y+d-1=y-1+d by omega,← e] at b
  have same : k y = k (y+d) := by
    revert a b
    cases k y <;> cases k (y+d) <;> cases k (y-1) <;> decide
  refine ⟨d,fun i => ⟨(p i).pos,?_,(p i).bits⟩⟩
  rw [show y+1+d=y+d+1 by omega,seg_snoc (by omega),seg_snoc (by omega),same,(p i).eq]

theorem shrink (h : Twice x y) (hx : 2 ≤ x) (wide : x+2 ≤ y) :
    ∃ u v, 2 ≤ u ∧ u ≤ v ∧ left u ≤ x ∧ y ≤ right v ∧ v-u < y-x ∧ Twice u v := by
  let u := last (x+2)
  let v := first (y-2)
  have hu : 2 ≤ u := last_max (by omega) (by rw [P_two]; omega)
  have lu : P u < x+2 ∧ x+2 ≤ P (u+1) := last_spec (by omega)
  have lv : y-2 < P v := first_spec _
  have rv : P v ≤ y-2+2 := first_le _
  have pu : x ≤ P u := by have := last_ge (show 1 ≤ x+2 by omega); unfold u; omega
  have uv := P_le_iff.mp (show P u ≤ P v by omega)
  have a : left u ≤ x := by unfold left; omega
  have b : y ≤ right v := by unfold right; omega
  have extra (e : P u = x) : k u = true := by
    have r := lu.2
    rw [P_succ,e] at r
    cases c : k u
    · rw [c] at r; simp [val] at r
    · rfl
  have l : Twice (left u) y := by
    unfold left
    by_cases e : P u = x
    · rw [e]
      exact h.before (by omega) wide (by simpa [e] using (SQ.run_len u).mp (extra e))
    · rwa [show P u-1 = x by omega]
  have r : Twice (left u) (right v) := by
    unfold right
    by_cases e : P v = y
    · rw [e]
      apply l.after (by omega)
      have prev : P (v-1) ≤ y-2 := by
        by_contra! bad
        have q : v ≤ v-1 := first_min bad
        omega
      have z := P_succ (v-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v),e] at z
      have dbl : k (v-1) = true := by
        cases c : k (v-1)
        · rw [c] at z; simp [val] at z; omega
        · rfl
      simpa [e] using (prev_double v (by omega)).mp dbl
    · rwa [show P v+1 = y by omega]
  refine ⟨u,v,hu,uv,a,b,?_,r.decode (by omega) uv⟩
  by_cases e : P u = x
  · by_cases f : u = v
    · omega
    have z := sub_le_P_sub (u+1) (v-(u+1))
    rw [Nat.add_sub_of_le (by omega),P_succ,extra e] at z
    simp only [val,ite_true] at z
    omega
  have z := sub_le_P_sub u (v-u)
  rw [Nat.add_sub_of_le uv] at z
  omega

#print axioms shrink
end Kol.Seeds
