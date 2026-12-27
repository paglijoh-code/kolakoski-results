import JoinOverlap
import BackForce
import CxSmooth
import ConstProg
import BreakRealize

/-! # Backward forcing in the smooth language and the bound on the unions
(results/structure/three-predecessors, results/returns/joined-intervals) -/
namespace Kol.Joined
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
open Kol.EndsTest Kol.RO Kol.FC Kol.MR

variable {q r a b c d x y z s t i n m u v e N A : ℕ}

/-- No other letter before the cut t is compatible, in the smooth language, with the letters
of K after t up to a cut beyond e. -/
def SBound (t e : ℕ) := ∀ m x, DB.Smooth (x :: seg t (t+m)) → x ≠ k (t-1) → t+m ≤ e

lemma no_triple {b : Bool} {w : List Bool} (h : DB.Smooth (b :: b :: b :: w)) : False := by
  have g := Kol.DB.smooth_infix (u := [b,b,b]) ⟨[],w,by simp⟩ h
  have := g 0 3 (by cases b <;> decide)
  omega

lemma sroot (ht : 1 ≤ t) (h : k t = k (t+1)) : SBound t (t+1) := by
  intro m x sm ne
  by_contra! l
  rw [seg_cons (by omega),seg_cons (by omega),← h] at sm
  have e : x = k t := by
    have := triple_start h ht
    revert ne; rw [this]; cases x <;> cases k t <;> simp
  rw [e] at sm
  exact no_triple sm

/-- The end of the word: the run e, seen from its first letter and the letter after it. -/
lemma tail_word (e : ℕ) : seg (P e) (P e+2) = E e.bodd (if k e then [true] else [false,false]) := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_self,k_P]
  have s := P_succ e
  by_cases h : k e
  · have t : k (P e+1) = k (P e) := by
      have := (bd_iff (show 1 ≤ P e+1 by omega)).not.mp (fun ⟨f,hf⟩ => by
        have l := P_lt_iff.mp (show P e < P f by omega)
        have := P_mono (show e+1 ≤ f by omega)
        rw [s,h] at this
        simp [val] at this
        omega)
      rw [Nat.add_sub_cancel] at this
      exact (not_not.mp this).symm
    rw [t,k_P,ite_eq_left h]
    cases e.bodd <;> rfl
  · have h' : k e = false := by simpa using h
    rw [h'] at s
    rw [show P e+1 = P (e+1) by rw [s]; rfl,k_P,Nat.bodd_succ,ite_eq_right h]
    cases e.bodd <;> rfl

lemma sstep (hr : 3 ≤ r) (re : r ≤ e) (h : SBound r e) : SBound (left r) (right e) := by
  intro m x sm ne
  by_contra! l
  have pr := le_P r
  have pe := P_mono re
  rw [left_eq] at ne
  rw [left_eq,right_eq] at l
  rw [left_eq] at sm
  have cut := Kol.DB.smooth_infix (u := x :: seg (P r-1) (P e+2))
    ⟨[],seg (P e+2) (P r-1+m),by
      rw [nil_append,cons_append,seg_append (by omega) (by omega)]⟩ sm
  have word : seg (P r-1) (P e+2) = (!r.bodd) :: (E r.bodd (seg r e) ++
      E e.bodd (if k e then [true] else [false,false])) := by
    rw [seg_cons (by omega),SQ.k_pred_P (by omega),Nat.sub_add_cancel (by omega),
      ← seg_append pe (Nat.le_add_right _ 2),E_seg re,tail_word]
  have par : (r.bodd ^^ (seg r e).length.bodd) = e.bodd := by
    rw [length_seg,← Nat.bodd_add,Nat.add_sub_cancel' re]
  have pd := prev_double r (by omega)
  have kp := SQ.k_pred_P (show 1 ≤ r by omega)
  have key : DB.Dw (x :: seg (P r-1) (P e+2)) = (!k (r-1)) :: seg r (e+1) := by
    rw [word,← par,← E_append,seg_snoc re]
    rw [show P r-1-1 = P r-2 by omega] at ne
    cases hk : k (r-1) <;> cases he : k e <;> rw [hk,kp] at pd
    · have hx : x = !r.bodd := by
        revert pd ne; cases x <;> cases k (P r-2) <;> cases r.bodd <;> simp
      subst hx
      have := CX.Dw_tf (!r.bodd) (seg r e ++ [false])
      simpa [E,val,replicate] using this
    · have hx : x = !r.bodd := by
        revert pd ne; cases x <;> cases k (P r-2) <;> cases r.bodd <;> simp
      subst hx
      have := CX.Dw_tt (!r.bodd) (seg r e)
      simpa [E,val,replicate] using this
    · have hx : x = r.bodd := by
        revert pd ne; cases x <;> cases k (P r-2) <;> cases r.bodd <;> simp
      subst hx
      have := CX.Dw_ff r.bodd (false :: (seg r e ++ [false]))
      simpa [E,val,replicate] using this
    · have hx : x = r.bodd := by
        revert pd ne; cases x <;> cases k (P r-2) <;> cases r.bodd <;> simp
      subst hx
      have := CX.Dw_ft r.bodd (false :: seg r e)
      simpa [E,val,replicate] using this
  have low := Dek.smooth_Dw cut
  rw [key,show e+1 = r+(e+1-r) by omega] at low
  have := h (e+1-r) (!k (r-1)) low (by cases k (r-1) <;> decide)
  omega

lemma schain : SBound 3 4 ∧ SBound 4 7 ∧ SBound 5 11 ∧ SBound 6 18 ∧ SBound 8 28 ∧ SBound 11 43 ∧
    SBound 16 65 := by
  have a := sroot (t := 3) (by decide) (by decide)
  have b := sstep (by decide) (by decide) a
  rw [show left 3 = 4 by decide,show right (3+1) = 7 by decide] at b
  have c := sstep (by decide) (by decide) b
  rw [show left 4 = 5 by decide,show right 7 = 11 by decide] at c
  have d := sstep (by decide) (by decide) c
  rw [show left 5 = 6 by decide,show right 11 = 18 by decide] at d
  have e := sstep (by decide) (by decide) d
  rw [show left 6 = 8 by decide,show right 18 = 28 by decide] at e
  have f := sstep (by decide) (by decide) e
  rw [show left 8 = 11 by decide,show right 28 = 43 by decide] at f
  have g := sstep (by decide) (by decide) f
  rw [show left 11 = 16 by decide,show right 43 = 65 by decide] at g
  exact ⟨a,b,c,d,e,f,g⟩

theorem sfourth (ht : 3 ≤ t) (no : ¬ Pairs.Small t) :
    ∃ e ≥ t, SBound t e ∧ e+6 ≤ left^[4] t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have t4 : 4 ≤ t := by unfold Pairs.Small at no; omega
    by_cases h : k t = k (t+1)
    · refine ⟨t+1,by omega,sroot (by omega) h,?_⟩
      have := lam_add (by decide : 3 ≤ 4) t4 4
      rw [show left^[4] 4 = 11 by decide] at this
      omega
    obtain ⟨r,hr⟩ := (bd_iff (show 1 ≤ t+1 by omega)).mpr h
    have r3 : 3 ≤ r := by
      by_contra! g
      have := P_mono (show r ≤ 2 by omega)
      rw [show P 2 = 3 by decide] at this
      omega
    have er : left r = t := by unfold left; omega
    have lt := left_grows r3
    by_cases s : Pairs.Small r
    · have big : t = 16 := by
        unfold Pairs.Small at s no
        rcases s with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show left 3 = 4 by decide] at er; omega
        · rw [show left 4 = 5 by decide] at er; omega
        · rw [show left 5 = 6 by decide] at er; omega
        · rw [show left 6 = 8 by decide] at er; omega
        · rw [show left 8 = 11 by decide] at er; omega
        · rw [show left 11 = 16 by decide] at er; omega
      subst big
      exact ⟨65,by decide,schain.2.2.2.2.2.2,by decide⟩
    obtain ⟨e,re,g,hi⟩ := ih r (by omega) r3 s
    have u := SQ.P_add3 e
    have v := SQ.P_add3 (e+3)
    have w := P_mono hi
    have pe := le_P e
    have ge := P_mono re
    refine ⟨right e,by unfold right; omega,er ▸ sstep r3 re g,?_⟩
    rw [← er,← Function.iterate_succ_apply,Function.iterate_succ_apply']
    have : left (left^[4] r) = P (left^[4] r)-1 := rfl
    unfold right
    rw [show e+3+3 = e+6 by omega] at v
    omega

/-- Theorem A(a) of three-predecessors, against all competitors in the smooth language. -/
theorem sforced (ht : 3 ≤ t) : ∃ e < 8*t, SBound t e := by
  by_cases s : Pairs.Small t
  · obtain ⟨a,b,c,d,e,f,_⟩ := schain
    unfold Pairs.Small at s
    rcases s with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,by decide,a⟩
    · exact ⟨_,by decide,b⟩
    · exact ⟨_,by decide,c⟩
    · exact ⟨_,by decide,d⟩
    · exact ⟨_,by decide,e⟩
    · exact ⟨_,by decide,f⟩
  obtain ⟨e,_,b,h⟩ := sfourth ht s
  refine ⟨e,?_,b⟩
  have p := P_third t
  have q := P_third (left t)
  have r := P_third (left^[2] t)
  have s := P_third (left^[3] t)
  have f (i : ℕ) : left^[i+1] t = P (left^[i] t)-1 := Function.iterate_succ_apply' _ _ _
  have a := f 0
  have b := f 1
  have c := f 2
  have d := f 3
  simp only [Function.iterate_zero_apply,Nat.zero_add,Function.iterate_one,Nat.reduceAdd] at a b c d
  omega

/-- The n letters after the cut A force the sites 3 through A in the smooth language. -/
def Forces (A n : ℕ) : Prop := ∀ w : List Bool, w.length = A-2 →
  DB.Smooth (w ++ seg A (A+n)) → w = seg 2 A

lemma Forces.mono (h : Forces A n) (l : n ≤ m) : Forces A m := fun w hw sm => h w hw
  (Kol.DB.smooth_infix ⟨[],seg (A+n) (A+m),by
    rw [nil_append,append_assoc,seg_append (by omega) (by omega)]⟩ sm)

lemma split_last {w : List Bool} (h : w.length = n+1) :
    ∃ v x, w = v ++ [x] ∧ v.length = n := by
  rcases w.eq_nil_or_concat with e | ⟨v,x,e⟩
  · rw [e] at h; simp at h
  · refine ⟨v,x,by simpa using e,?_⟩
    rw [e] at h; simpa using h

/-- One step of the forcing, from the cut x+1 to the cut x. -/
lemma force_one {v w : List Bool} {l : Bool} (hx : 2 ≤ x) (xA : x+1 ≤ A)
    (sm : DB.Smooth (w ++ seg A (A+7*(A+1)))) (e : w = (v ++ [l]) ++ seg (x+1) A) :
    w = v ++ seg x A := by
  obtain ⟨f,lt,b⟩ := sforced (show 3 ≤ x+1 by omega)
  have same : l = k x := by
    by_contra ne
    have := b (A+7*(A+1)-(x+1)) l (Kol.DB.smooth_infix ⟨v,[],by
      rw [e,append_nil,Nat.add_sub_of_le (by omega),
        ← seg_append xA (Nat.le_add_right A (7*(A+1)))]
      simp⟩ sm) ne
    omega
  rw [e,same,seg_cons (show x < A by omega)]
  simp

/-- Corollary A1(a) of three-predecessors for the block from site 3 through A. -/
theorem forces (hA : 2 ≤ A) : Forces A (7*(A+1)) := by
  intro w hw sm
  have go (n x : ℕ) (hx : 2 ≤ x) (e : x+n = A) :
      ∃ v, w = v ++ seg x A ∧ v.length = x-2 := by
    induction n generalizing x with
    | zero => rw [Nat.add_zero] at e; subst e; exact ⟨w,by simp [seg_self],hw⟩
    | succ n ih =>
      obtain ⟨v,e',l⟩ := ih (x+1) (by omega) (by omega)
      rw [show x+1-2 = x-2+1 by omega] at l
      obtain ⟨u,c,rfl,l'⟩ := split_last l
      exact ⟨u,force_one hx (by omega) sm e',l'⟩
  obtain ⟨v,e,l⟩ := go (A-2) 2 le_rfl (by omega)
  rwa [length_eq_zero_iff.mp l,nil_append] at e

/-- The least continuation length that forces the sites 3 through A. -/
noncomputable def B₀ (A : ℕ) : ℕ := sInf {n | Forces A n}

theorem B₀_forces (hA : 2 ≤ A) : Forces A (B₀ A) :=
  Nat.sInf_mem (s := {n | Forces A n}) ⟨_,forces hA⟩

theorem B₀_le (hA : 2 ≤ A) : B₀ A ≤ 7*(A+1) := Nat.sInf_le (forces hA)

/-- An exchanged occurrence of the expanded prefix of H is the pad of an occurrence of H. -/
lemma flip_pad (hb : 2 ≤ b) : Seeds.flip (seg 2 (P b+1)) = Breaks.pad true (seg 2 b) := by
  have := le_P b
  have w := pad_word (show 1 ≤ 2 by decide) hb
  rw [show left 2 = 2 by decide,right_eq] at w
  have e : (seg 2 b).length.bodd = b.bodd := by
    have : b.bodd = (Nat.bodd 2 ^^ (b-2).bodd) := by
      rw [← Nat.bodd_add,Nat.add_sub_cancel' hb]
    rw [length_seg,this]; cases (b-2).bodd <;> rfl
  have f := E_not_map (seg 2 b) false
  rw [Bool.not_false] at f
  rw [w,Breaks.pad,e,f]
  simp [Seeds.flip]

/-- Under condition 1 the exchanged prefixes of K after cut 2 do not recur at all lengths. -/
lemma no_flipped (h : NoCut) : ∃ n, ∀ A ≥ n, ¬ Swap 2 A := by
  by_contra! g
  obtain ⟨B,hB⟩ := ext h (show 3 ≤ 4 by decide)
  obtain ⟨A,hA,w⟩ := g (P (B+5)+1)
  have pb := le_P (B+5)
  have w' := w.sub le_rfl (show 2 ≤ P (B+5)+1 by omega) hA
  have far : Far 0 2 (B+5) := by
    intro M
    obtain ⟨p,hp,e⟩ := w' (2*M+1)
    rw [flip_pad (by omega)] at e
    obtain ⟨x,hx,_,e'⟩ := Breaks.decode (a := p) (b := p+(P (B+5)+1-2)-1) (by omega)
      (by rw [Nat.sub_add_cancel (by omega)]; exact e)
    have := P_sub_le (Nat.zero_le x)
    rw [P_zero] at this
    rw [length_seg] at e'
    exact ⟨x,by omega,e',rfl⟩
  have := hB (B+5) (far.sub (by decide) (by omega) le_rfl)
  omega

lemma flip_back (w : List Bool) : (Seeds.flip w).map (!·) = w := by
  simp [Seeds.flip,Function.comp_def]

/-- **The upper bound.** Under condition 1 every sufficiently late union that recurs after
exchange is shorter than the forcing length of its start. -/
theorem upper (h : NoCut) : ∃ S, ∀ A D, S ≤ A → A ≤ D → Swap A D → D-A < B₀ A := by
  obtain ⟨n,hn⟩ := no_flipped h
  refine ⟨n+2,fun A D hA AD w => ?_⟩
  by_contra! l
  have F := (B₀_forces (show 2 ≤ A by omega)).mono l
  refine hn A (by omega) fun N => ?_
  obtain ⟨p,hp,e⟩ := w (N+A)
  refine ⟨p-(A-2),by omega,?_⟩
  have sm := DB.smooth_seg (p-(A-2)) (p+(D-A))
  rw [← seg_append (show p-(A-2) ≤ p by omega) (Nat.le_add_right p (D-A)),e] at sm
  have sm' := CP.smooth_not sm
  have g := F ((seg (p-(A-2)) p).map (!·)) (by rw [length_map,length_seg]; omega) (by
    rw [Nat.add_sub_cancel' AD]
    rwa [map_append,flip_back] at sm')
  rw [Nat.sub_add_cancel (by omega),← g]
  exact (flip_back _).symm

/-- The published form, for the consecutive pairs of condition 2. -/
theorem upper_pair (h : NoCut) : ∃ S, ∀ a b c d, S ≤ a → Nb 0 a b c d → Swap a d →
    d-a < B₀ a ∧ d-a < 7*(a+1) := by
  obtain ⟨S,hS⟩ := upper h
  refine ⟨S,fun a b c d ha nb w => ?_⟩
  have := hS a d ha nb.ad w
  have := B₀_le (show 2 ≤ a by have := nb.first.four; omega)
  omega

#print axioms sforced
#print axioms forces
#print axioms upper_pair
end Kol.Joined
