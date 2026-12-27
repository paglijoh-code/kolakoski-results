import EndTest
import GapMeet
import ColFork

/-! five-cycle-gaps, "A designated 1 under the row bound alone". -/
namespace Kol.Pairs.Five
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.TailTwo
variable {a b c d e x y z r q n m N M B i j u v t s : ℕ} {w : List Bool}

/-- The five distinguished letters, alternately 11221 and 12211. -/
def five (i : ℕ) : List Bool :=
  if i.bodd then [false,true,true,false,false] else [false,false,true,true,false]

/-- The letters before the five, padded with odd parity just before the five. -/
def lft : ℕ → List Bool
  | 0 => []
  | i+1 => (lft i).length.bodd :: (Kol.E (!(lft i).length.bodd) (lft i) ++ [true])

/-- The letters after the five, padded with even parity just after the five. -/
def rgt : ℕ → List Bool
  | 0 => []
  | i+1 => true :: (Kol.E false (rgt i) ++ [(rgt i).length.bodd])

/-- The word W_i of the note. -/
def mark (i : ℕ) : List Bool := lft i ++ (five i ++ rgt i)

/-- W_i occurs with the cut u just before its distinguished five. -/
structure Oc (i u : ℕ) : Prop where
  room : (lft i).length ≤ u
  left : seg (u-(lft i).length) u = lft i
  mid : seg u (u+5) = five i
  right : seg (u+5) (u+5+(rgt i).length) = rgt i

def Often (w : List Bool) := ∀ N, ∃ s ≥ N, seg s (s+w.length) = w

lemma five_length (i : ℕ) : (five i).length = 5 := by unfold five; split <;> rfl

lemma oc_iff (s : ℕ) : seg s (s+(mark i).length) = mark i ↔ Oc i (s+(lft i).length) := by
  have l : s+(mark i).length = s+(lft i).length+5+(rgt i).length := by
    unfold mark; rw [length_append,length_append,five_length]; omega
  rw [l,← seg_append (b := s+(lft i).length) (by omega) (by omega),
    ← seg_append (a := s+(lft i).length) (b := s+(lft i).length+5) (by omega) (by omega)]
  unfold mark
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := append_inj h (by rw [length_seg]; omega)
    obtain ⟨h2,h3⟩ := append_inj h2 (by rw [length_seg,five_length]; omega)
    exact ⟨by omega,by rwa [Nat.add_sub_cancel],h2,h3⟩
  · intro h
    have := h.left
    rw [Nat.add_sub_cancel] at this
    rw [this,h.mid,h.right]

lemma often_iff : Often (mark i) ↔ ∀ N, ∃ u ≥ N, Oc i u := by
  constructor
  · intro h N
    obtain ⟨s,l,e⟩ := h N
    exact ⟨_,by omega,(oc_iff s).1 e⟩
  · intro h N
    obtain ⟨u,l,o⟩ := h (N+(lft i).length)
    refine ⟨u-(lft i).length,by omega,(oc_iff _).2 ?_⟩
    rwa [Nat.sub_add_cancel o.room]

/-- Actual padding from an odd cut gives the next word. -/
lemma Oc.next (o : Oc i u) (big : (lft i).length+3 ≤ u) (odd : u.bodd = true) :
    Oc (i+1) (ReturnGaps.right u) := by
  have hr : ReturnGaps.right u = P u+1 := rfl
  let s := u-(lft i).length
  have su : s+(lft i).length = u := Nat.sub_add_cancel o.room
  have sb : s.bodd = !(lft i).length.bodd := by
    have := congrArg Nat.bodd su
    rw [Nat.bodd_add,odd] at this
    revert this; generalize s.bodd = p; generalize (lft i).length.bodd = q
    revert p q; decide
  have e1 : Kol.E (!(lft i).length.bodd) (lft i) = seg (P s) (P u) := by
    rw [← sb,← E_seg (show s ≤ u by omega)]; exact congrArg _ o.left.symm
  have ps := P_mono (show s ≤ u by omega)
  have gs := le_P s
  have k1 : k (P s-1) = (lft i).length.bodd := by rw [SQ.k_pred_P (by omega),sb,Bool.not_not]
  have k2 : k (P u) = true := by rw [k_P,odd]
  have hl : seg (P s-1) (P u+1) = lft (i+1) := by
    rw [seg_cons (by omega),show P s-1+1 = P s by omega,seg_snoc ps,k1,k2,← e1]; rfl
  have ll : (lft (i+1)).length = P u+1-(P s-1) := by rw [← hl,length_seg]
  have vb : (u+5).bodd = false := by rw [Nat.bodd_add,odd]; rfl
  have em : Kol.E true (five i) = seg (P u) (P (u+5)) := by
    rw [← odd,← E_seg (show u ≤ u+5 by omega),o.mid]
  have mm : Kol.E true (five i) = true :: (five (i+1) ++ [true]) := by
    unfold five; rw [Nat.bodd_succ]; cases i.bodd <;> rfl
  have len := congrArg List.length em
  rw [mm,length_seg,length_cons,length_append,five_length] at len
  have len : P (u+5) = P u+7 := by simp only [length_cons,length_nil] at len; omega
  have hm : seg (P u+1) (P u+1+5) = five (i+1) := by
    rw [len,seg_cons (by omega),show P u+7 = P u+6+1 by omega,seg_snoc (by omega),mm] at em
    exact ((append_inj (List.cons.inj em).2 (by rw [length_seg,five_length]; omega)).1).symm
  let z := u+5+(rgt i).length
  have vz : u+5 ≤ z := Nat.le_add_right _ _
  have zb : z.bodd = (rgt i).length.bodd := by
    change (u+5+(rgt i).length).bodd = _
    rw [Nat.bodd_add,vb,Bool.false_xor]
  have pz := P_mono vz
  have e2 : Kol.E false (rgt i) = seg (P (u+5)) (P z) := by
    rw [← vb,← E_seg vz]; exact congrArg _ o.right.symm
  have k3 : k (P (u+5)-1) = true := by rw [SQ.k_pred_P (by omega),vb]; rfl
  have k4 : k (P z) = (rgt i).length.bodd := by rw [k_P,zb]
  have hh : seg (P (u+5)-1) (P z+1) = rgt (i+1) := by
    rw [seg_cons (by omega),show P (u+5)-1+1 = P (u+5) by omega,seg_snoc pz,k3,k4,← e2]; rfl
  have lr : (rgt (i+1)).length = P z+1-(P (u+5)-1) := by rw [← hh,length_seg]
  refine ⟨by omega,?_,?_,?_⟩
  · rw [ll,hr,show P u+1-(P u+1-(P s-1)) = P s-1 by omega]; exact hl
  · rw [hr]; exact hm
  · rw [lr,hr,show P u+1+5 = P (u+5)-1 by omega,
      show P (u+5)-1+(P z+1-(P (u+5)-1)) = P z+1 by omega]; exact hh

/-- The right flanks are the prefixes of K₃K₄… ending at the iterated right cuts of 2. -/
lemma rgt_eq (i : ℕ) : rgt i = seg 2 (endCut i) := by
  induction i with
  | zero => exact (seg_self 2).symm
  | succ i ih =>
    have l := long i
    have p2 : P 2 = 3 := by decide
    have m := P_mono (show 2 ≤ endCut i by omega)
    have len : (rgt i).length.bodd = (endCut i).bodd := by
      rw [ih,length_seg]
      have := congrArg Nat.bodd (show endCut i-2+2 = endCut i by omega)
      rwa [Nat.bodd_add,show Nat.bodd 2 = false from rfl,Bool.xor_false] at this
    have e := E_seg (show 2 ≤ endCut i by omega)
    rw [show Nat.bodd 2 = false from rfl,p2] at e
    change true :: (Kol.E false (rgt i) ++ [(rgt i).length.bodd]) = _
    have m' : 3 ≤ P (endCut i) := p2 ▸ m
    rw [end_step,len,ih,e,seg_snoc (show 2 ≤ P (endCut i) by omega),k_P,
      seg_cons (show 2 < P (endCut i) by omega),show k 2 = true by decide]
    rfl

lemma tail_of_unbounded (h : ∀ n, ∃ i ≥ n, Often (mark i)) : TailRec := by
  intro a b a2 ab N
  obtain ⟨i,ib,o⟩ := h b
  obtain ⟨u,un,oc⟩ := often_iff.1 o N
  have l := long i
  have w := oc.right
  rw [rgt_eq,length_seg] at w
  have w := seg_sub (show seg 2 (2+(endCut i-2)) = seg (u+5) (u+5+(endCut i-2)) by
    rw [w,show 2+(endCut i-2) = endCut i by omega]) a2 (show a+(b-a) ≤ _ by omega)
  refine ⟨u+5+(a-2),u+5+(a-2)+(b-a),by omega,by omega,?_⟩
  rw [show u+5+(a-2) = a-2+(u+5) by omega,← w,show a+(b-a) = b by omega]

/-- W₁ occurs at sites 23 through 31 and recurs. -/
lemma first_often : Often (mark 1) := by
  intro N
  have c := Kol.Columns.transferOften (n := 16) (phs 6 5) (Kol.Columns.six _ (length_phs _ _))
  rw [length_phs] at c
  obtain ⟨y,l,e⟩ := Kol.Strips.recurring.1 c (N+5)
  have h0 : At 6 5 5 y := ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],e⟩
  have h1 := pad_at (by decide) le_rfl (by omega) h0
  have g1 := left_grows (show 3 ≤ y by omega)
  have h2 := pad_at (by decide) (by decide) (by omega) h1
  have g2 := left_grows (show 3 ≤ left y by omega)
  have h3 := pad_at (by decide) (by decide) (by omega) h2
  have g3 := left_grows (show 3 ≤ left (left y) by omega)
  have h4 := pad_at (by decide) (by decide +kernel) (by omega) h3
  have g4 := left_grows (show 3 ≤ left (left (left y)) by omega)
  rw [show left (left (left (left 5))) = 16 by decide +kernel,
    show right (right (right (right 5))) = 33 by decide +kernel] at h4
  have h := (h4.sub (x := 22) (z := 31) (by omega) (by omega) (by omega)).word
  refine ⟨_,?_,(show seg _ (_+(mark 1).length) = _ from h).trans ?_⟩
  · omega
  · decide +kernel

/-- With no recurrence of the tail, a last recurrent word exists. -/
theorem last_word (no : ¬ TailRec) :
    ∃ t ≥ 1, Often (mark t) ∧ ∀ i > t, ¬ Often (mark i) := by
  classical
  have b : ∃ n, ∀ i ≥ n, ¬ Often (mark i) := by
    by_contra! h; exact no (tail_of_unbounded h)
  have n0 := Nat.find_spec b
  have n1 : 1 < Nat.find b := by
    by_contra! q; exact n0 1 q first_often
  have m := Nat.find_min b (show Nat.find b-1 < Nat.find b by omega)
  push Not at m
  obtain ⟨i,l,o⟩ := m
  have il : i < Nat.find b := by by_contra! q; exact n0 i q o
  exact ⟨i,by omega,o,fun j h => n0 j (by omega)⟩

/-- Late occurrences of a last recurrent word have an even cut before the five. -/
lemma even_late (h : ¬ Often (mark (t+1))) : ∃ N, ∀ u ≥ N, Oc t u → u%2 = 0 := by
  by_contra! q
  apply h
  rw [often_iff]
  intro N
  obtain ⟨u,l,o,p⟩ := q (N+(lft t).length+3)
  have g := le_P u
  refine ⟨_,?_,o.next (by omega) (by
    rw [Nat.mod_two_of_bodd] at p; revert p; cases u.bodd <;> simp)⟩
  change N ≤ P u+1; omega

end Kol.Pairs.Five
