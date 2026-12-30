import OneGap

/-! one-defect: quiet pairs (consecutive under every padding, with a positive gap throughout),
their words, and two of them around one empty root. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d e f x y z w r q n m N M B t i j u v a' b' c' d' x' y' z' w' s : ℕ}

/-- The gap after [c,d] stays a single positive gap for ever. -/
def Quiet (c d c' d' : ℕ) := ∀ t, It Supply c d c' d' t ∧ right^[t] d < left^[t] c'

lemma Quiet.nx (h : Quiet c d c' d') : Nx Supply c d c' d' := (h 0).1
lemma Quiet.lt (h : Quiet c d c' d') : d < c' := (h 0).2
lemma Quiet.pad (h : Quiet c d c' d') : Quiet (left c) (right d) (left c') (right d') := fun t => by
  have := h (t+1)
  unfold It at this ⊢
  simpa only [Function.iterate_succ_apply] using this
lemma Quiet.iter (h : Quiet c d c' d') (t : ℕ) :
    Quiet (left^[t] c) (right^[t] d) (left^[t] c') (right^[t] d') := by
  induction t with
  | zero => exact h
  | succ t ih => simpa only [Function.iterate_succ_apply'] using ih.pad
lemma Quiet.of_pad (n : Nx Supply c d c' d') (l : d < c')
    (h : Quiet (left c) (right d) (left c') (right d')) : Quiet c d c' d' := fun t => by
  match t with
  | 0 => exact ⟨n,l⟩
  | t+1 =>
    have := h t
    unfold It at this ⊢
    simpa only [Function.iterate_succ_apply] using this

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B)
include A R

/-- The five possible steps of a quiet gap. -/
theorem Quiet.step (h : Quiet c d c' d') :
    (seg d c' = Gap.D ∧ d.bodd = false ∧ seg (right d) (left c') = Gap.X) ∨
    (seg d c' = Gap.D ∧ d.bodd = true ∧ seg (right d) (left c') = Gap.Y) ∨
    (seg d c' = Gap.X ∧ d.bodd = false ∧ seg (right d) (left c') = Gap.D) ∨
    (seg d c' = Gap.Y ∧ d.bodd = true ∧ seg (right d) (left c') = Gap.D) ∨
    (seg d c' = Gap.Z ∧ d.bodd = true ∧ seg (right d) (left c') = Gap.D) := by
  let w (t : ℕ) := seg (right^[t] d) (left^[t] c')
  have len (t : ℕ) : (w t).length = left^[t] c'-right^[t] d := length_seg _ _
  have next (t : ℕ) : w (t+1) = Gap.step (right^[t] d).bodd (w t) := by
    unfold w
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact gap_step (h t).2
  have good (t : ℕ) : Gap.ok (w t) = true := by
    have := ok_seg (left^[t] c'-right^[t] d) (right^[t] d)
    rwa [Nat.add_sub_of_le (h t).2.le] at this
  have pos (t : ℕ) : 1 ≤ (w t).length := by have := (h t).2; rw [len]; omega
  have ev : ∃ T, ∀ t ≥ T, w t = Gap.D ∨ w t = Gap.X ∨ w t = Gap.Y := by
    obtain ⟨T,hT⟩ := gap_chain A (sup_supply) R fun t => (h t).1
    exact ⟨T,fun t ht => ((hT t ht).resolve_left (by have := (h t).2; omega)).1⟩
  have key := Gap.from_start next good pos (fun t g => by
      rw [len] at g ⊢
      rw [len,Function.iterate_succ_apply',Function.iterate_succ_apply']
      have p1 := SQ.P_add3 (right^[t] d)
      have p2 := SQ.P_add3 (right^[t] d+3)
      have p3 := SQ.P_add3 (right^[t] d+3+3)
      have p4 := SQ.P_add_ge (show right^[t] d+3+3+3 ≤ left^[t] c' by omega)
      unfold left right at *
      omega) ev
  have k0 := key 0
  have k1 := key 1
  have cases0 := Gap.high k0.1 k0.2
  have fine : Gap.fine (w 0) = true := by
    have := fine_seg (c'-d) d
    rwa [Nat.add_sub_of_le h.lt.le] at this
  have r1 := k1.2
  rw [next 0] at r1
  have four : w 0 = Gap.D ∨ w 0 = Gap.X ∨ w 0 = Gap.Y ∨ w 0 = Gap.Z := by
    rcases cases0 with e | e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · rw [e] at fine; exact absurd fine (by decide)
  have st := Gap.steps four r1
  rw [← next 0] at st
  exact st

lemma Quiet.width (h : Quiet c d c' d') : c' = d+4 ∨ c' = d+5 := by
  have l := length_seg d c'
  have := h.lt
  rcases h.step A R with e | e | e | e | e <;> rw [e.1] at l <;>
    simp only [Gap.D,Gap.X,Gap.Y,Gap.Z,List.length_cons,List.length_nil] at l <;> omega

/-- Two quiet gaps around the empty root r. -/
def Ev (c d r e f : ℕ) := Quiet c d r r ∧ Quiet r r e f

lemma Ev.base (h : Ev c d r e f) :
    (seg d r = Gap.D ∧ seg r e = Gap.X ∧ d.bodd = false) ∨
    (seg d r = Gap.Y ∧ seg r e = Gap.D ∧ d.bodd = true) := by
  have l1 := h.1.lt
  have l2 := h.2.lt
  have len := length_seg d r
  have fine := fine_seg (e-d) d
  rw [Nat.add_sub_of_le (by omega),← seg_append l1.le l2.le] at fine
  rcases h.1.step A R with p | p | p | p | p <;> rcases h.2.step A R with q | q | q | q | q <;>
    rw [p.1,q.1] at fine <;> first
    | exact absurd fine (by decide)
    | exact Or.inr ⟨p.1,q.1,p.2.1⟩
    | (refine Or.inl ⟨p.1,q.1,?_⟩
       rw [p.1] at len
       have four : r = d+4 := by simp only [Gap.D,List.length_cons,List.length_nil] at len; omega
       have o := q.2.1
       rw [four] at o
       simpa using o)
end

/-- Two four-cut patterns with the same first parity, words and lengths. -/
structure Same (x y z w x' y' z' w' : ℕ) : Prop where
  par : x.bodd = x'.bodd
  one : seg x y = seg x' y'
  two : seg y z = seg y' z'
  three : seg z w = seg z' w'

lemma seg_len (h : seg x y = seg x' y') : y-x = y'-x' := by
  have := congrArg List.length h
  rwa [length_seg,length_seg] at this

/-- One padding of both patterns, apart from the new first parity. -/
lemma Same.step (h : Same x y z w x' y' z' w') (xy2 : x+2 ≤ y) (yz : y ≤ z) (zw2 : z+2 ≤ w)
    (xy2' : x'+2 ≤ y') (yz' : y' ≤ z') (zw2' : z'+2 ≤ w') :
    seg (right x) (left y) = seg (right x') (left y') ∧
    seg (left y) (right z) = seg (left y') (right z') ∧
    seg (right z) (left w) = seg (right z') (left w') := by
  have xy : x < y := by omega
  have zw : z < w := by omega
  have xy' : x' < y' := by omega
  have zw' : z' < w' := by omega
  have whole : seg x w = seg x' w' := by
    rw [← seg_append xy.le (yz.trans zw.le),← seg_append yz zw.le,
      ← seg_append xy'.le (yz'.trans zw'.le),← seg_append yz' zw'.le,h.one,h.two,h.three]
  have big : seg (right x) (left w) = seg (right x') (left w') := by
    rw [gap_step (by omega),gap_step (by omega),whole,h.par]
  have e1 := P_eq_add xy.le
  have e2 := P_eq_add yz
  have e3 := P_eq_add zw.le
  have f1 := P_eq_add xy'.le
  have f2 := P_eq_add yz'
  have f3 := P_eq_add zw'.le
  rw [h.one] at e1
  rw [h.two] at e2
  rw [h.three] at e3
  have a1 := SQ.P_add_ge xy.le
  have a2 := P_mono yz
  have a3 := SQ.P_add_ge zw.le
  have b1 := SQ.P_add_ge xy'.le
  have b2 := P_mono yz'
  have b3 := SQ.P_add_ge zw'.le
  have at0 : At 0 (right x') (left w') (right x) := ⟨by
    rw [← big]; congr 1; unfold left right; omega,rfl⟩
  have s1 := (at0.sub (x := right x') (z := left y') le_rfl (by unfold left right; omega)
    (by unfold left; omega)).word
  have s2 := (at0.sub (x := left y') (z := right z') (by unfold left right; omega)
    (by unfold left right; omega) (by unfold left right; omega)).word
  have s3 := (at0.sub (x := right z') (z := left w') (by unfold right; omega)
    (by unfold left right; omega) le_rfl).word
  refine ⟨?_,?_,?_⟩
  · rw [← s1]; unfold left right; congr 1 <;> omega
  · rw [← s2]; unfold left right; congr 1 <;> omega
  · rw [← s3]; unfold left right; congr 1 <;> omega

section
variable (A : ¬ Supply 3 3) (R : Rows Supply B)
include A R

/-- Exactly one of the two gaps reads 1221. -/
def OneD (u v : List Bool) :=
  (u = Gap.D ∧ (v = Gap.X ∨ v = Gap.Y)) ∨ (v = Gap.D ∧ (u = Gap.X ∨ u = Gap.Y))

theorem Ev.same (h : Ev c d r e f) (g : Ev c' d' r' e' f') (p : d.bodd = d'.bodd) (s : ℕ) :
    Same (right^[s] d) (left^[s] r) (right^[s] r) (left^[s] e)
      (right^[s] d') (left^[s] r') (right^[s] r') (left^[s] e') ∧
    OneD (seg (right^[s] d) (left^[s] r)) (seg (right^[s] r) (left^[s] e)) := by
  induction s with
  | zero =>
    have self (r : ℕ) : seg r r = [] := seg_self r
    rcases h.base A R with a | a <;> rcases g.base A R with b | b
    · exact ⟨⟨p,a.1.trans b.1.symm,(self _).trans (self _).symm,a.2.1.trans b.2.1.symm⟩,
        Or.inl ⟨a.1,Or.inl a.2.1⟩⟩
    · rw [a.2.2,b.2.2] at p; exact absurd p (by decide)
    · rw [a.2.2,b.2.2] at p; exact absurd p (by decide)
    · exact ⟨⟨p,a.1.trans b.1.symm,(self _).trans (self _).symm,a.2.1.trans b.2.1.symm⟩,
        Or.inr ⟨a.2.1,Or.inr a.1⟩⟩
  | succ s ih =>
    obtain ⟨sm,one⟩ := ih
    have lr (r t : ℕ) : left^[t] r ≤ right^[t] r := by
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        have := P_mono ih
        change P _ - 1 ≤ P _ + 1
        omega
    have h1 := h.1.iter s
    have h2 := h.2.iter s
    have g1 := g.1.iter s
    have g2 := g.2.iter s
    have wd {c d c' d' : ℕ} (h : Quiet c d c' d') : d+2 ≤ c' := by
      have := h.width A R; omega
    have st := sm.step (wd h1) (lr _ _) (wd h2) (wd g1) (lr _ _) (wd g2)
    have n1 := h1.step A R
    have n2 := h2.step A R
    have m1 := h1.pad.step A R
    have m2 := h2.pad.step A R
    have o1 := g1.pad.step A R
    have o2 := g2.pad.step A R
    simp only [Function.iterate_succ_apply']
    have one' : OneD (seg (right (right^[s] d)) (left (left^[s] r)))
        (seg (right (right^[s] r)) (left (left^[s] e))) := by
      unfold OneD at one ⊢
      rcases one with ⟨u,v⟩ | ⟨u,v⟩
      · rcases n1 with q | q | q | q | q
        · refine Or.inr ⟨?_,Or.inl q.2.2⟩
          rcases n2 with q' | q' | q' | q' | q'
          · rw [q'.1] at v; exact absurd v (by decide)
          · rw [q'.1] at v; exact absurd v (by decide)
          · exact q'.2.2
          · exact q'.2.2
          · exact q'.2.2
        · refine Or.inr ⟨?_,Or.inr q.2.2⟩
          rcases n2 with q' | q' | q' | q' | q'
          · rw [q'.1] at v; exact absurd v (by decide)
          · rw [q'.1] at v; exact absurd v (by decide)
          · exact q'.2.2
          · exact q'.2.2
          · exact q'.2.2
        all_goals rw [q.1] at u; exact absurd u (by decide)
      · rcases n2 with q | q | q | q | q
        · refine Or.inl ⟨?_,Or.inl q.2.2⟩
          rcases n1 with q' | q' | q' | q' | q'
          · rw [q'.1] at v; exact absurd v (by decide)
          · rw [q'.1] at v; exact absurd v (by decide)
          · exact q'.2.2
          · exact q'.2.2
          · exact q'.2.2
        · refine Or.inl ⟨?_,Or.inr q.2.2⟩
          rcases n1 with q' | q' | q' | q' | q'
          · rw [q'.1] at v; exact absurd v (by decide)
          · rw [q'.1] at v; exact absurd v (by decide)
          · exact q'.2.2
          · exact q'.2.2
          · exact q'.2.2
        all_goals rw [q.1] at u; exact absurd u (by decide)
    refine ⟨⟨?_,st.1,st.2.1,st.2.2⟩,one'⟩
    have len1 := seg_len st.1
    have len2 := seg_len st.2.1
    have a1 := h1.pad.lt
    have a2 := lr r (s+1)
    have b1 := g1.pad.lt
    have b2 := lr r' (s+1)
    simp only [Function.iterate_succ_apply'] at a2 b2
    -- the side reading 2211 or 1122 fixes its own parity
    have side {p q p' q' : ℕ} {u u' : ℕ} {v v' : ℕ} (hp : Quiet p q u u') (hp' : Quiet p' q' v v')
        (e : seg q u = seg q' v) (o : seg q u = Gap.X ∨ seg q u = Gap.Y) : q.bodd = q'.bodd := by
      have s1 := hp.step A R
      have s2 := hp'.step A R
      rw [← e] at s2
      rcases o with o | o <;> rw [o] at s1 s2 <;>
        simp only [show (Gap.X = Gap.D) = False by simp [Gap.X,Gap.D],
          show (Gap.X = Gap.Y) = False by simp [Gap.X,Gap.Y],
          show (Gap.X = Gap.Z) = False by simp [Gap.X,Gap.Z],
          show (Gap.Y = Gap.D) = False by simp [Gap.Y,Gap.D],
          show (Gap.Y = Gap.X) = False by simp [Gap.Y,Gap.X],
          show (Gap.Y = Gap.Z) = False by simp [Gap.Y,Gap.Z],
          false_and,false_or,or_false,true_and] at s1 s2 <;> exact s1.1.trans s2.1.symm
    unfold OneD at one'
    rcases one' with ⟨_,v⟩ | ⟨_,v⟩
    · have q := side h2.pad g2.pad st.2.2 v
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (a1.le.trans a2)
      have hn' : right (right^[s] r') = right (right^[s] d')+n := by omega
      rw [hn,hn',Nat.bodd_add,Nat.bodd_add] at q
      exact (Bool.xor_left_inj).mp q
    · exact side h1.pad g1.pad st.1 v

/-- Two events with the same first parity are the same. -/
theorem Ev.unique (h : Ev c d r e f) (g : Ev c' d' r' e' f') (p : d.bodd = d'.bodd) : c = c' := by
  have no {c d r e f c' d' r' e' f' : ℕ} (h : Ev c d r e f) (g : Ev c' d' r' e' f')
      (p : d.bodd = d'.bodd) (l : d < d') : False := by
    have d4 : 4 ≤ d := h.1.nx.1.1.trans h.1.nx.1.2.1
    apply h.1.nx.cut sup_supply A (x := d) (y := d+1) (by omega) (by omega) h.1.lt d4
    apply (hit_supply (by omega)).mp
    intro q
    refine ⟨d',l,?_,?_⟩
    · have s := (h.same A R g p 0).1.one
      have a := h.1.lt
      have b := g.1.lt
      simp only [Function.iterate_zero,id_eq] at s
      rw [seg_cons a,seg_cons b] at s
      rw [Nat.add_sub_cancel_left,seg_single,seg_single,(List.cons.inj s).1]
    · exact itinerary q _ _ fun s => (h.same A R g p s).1.par.symm
  rcases Nat.lt_trichotomy d d' with l | l | l
  · exact (no h g p l).elim
  · exact h.1.nx.1.last (l ▸ g.1.nx.1)
  · exact (no g h p.symm l).elim
end

#print axioms Quiet.step
#print axioms Ev.unique
end Kol.Pairs
