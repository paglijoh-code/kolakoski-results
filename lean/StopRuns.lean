import StopPath
import TailDistance
import FinLong

/-! # Constant strings of choices (results/structure/stopped-runs, section 2)

H is K from site 3, that is `seg 2 _`. The two rows are rev(H) w H with w = 11221 or 12211. -/
namespace Kol.Stop
open List Kol.Seeds Kol.ReturnGaps Kol.ReturnPads Kol.TailTwo

variable {e m n : ℕ}

/-- The finite window rev(Hₙ) w Hₙ, with w = 12211 for `true` and w = 11221 for `false`. -/
def Win (c : Bool) (n : ℕ) : List Bool := (seg 2 (2+n)).reverse ++ Z false c ++ seg 2 (2+n)

def Occ (w : List Bool) : Prop := ∃ p, seg p (p+w.length) = w

lemma Occ.infix {w v : List Bool} (h : Occ w) (i : v <:+: w) : Occ v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,_,hq⟩ := Dek.occ_infix hp i
  exact ⟨q,hq⟩

lemma occ_seg (a b : ℕ) (h : a ≤ b) : Occ (seg a b) := ⟨a,by rw [length_seg,Nat.add_sub_cancel' h]⟩

lemma Z_rev (c : Bool) : (Z false c).reverse = Z false (!c) := by cases c <;> rfl

/-- Words that grow by one expansion each. -/
lemma mirror_words (A : ℕ → List Bool) {a b c d : Bool}
    (st : ∀ i < m, F (A i) <+: A (i+1)) (h0 : [a,b,c,d] <+: A 0)
    (hh : c = true ∨ b = true ∨ a = true) :
    ∃ b0 : Bool, ∀ i, 3+i ≤ m → Z a (b0 ^^ i.bodd) ++ seg 2 (u i) <+: A (3+i) := by
  refine ⟨!b && !a,fun i hi => ?_⟩
  induction i with
  | zero =>
    rw [show u 0 = 2 from rfl,seg_self,append_nil,Nat.bodd_zero,Bool.xor_false]
    exact (launch a b c d hh).trans ((F_mono ((F_mono ((F_mono h0).trans (st 0 (by omega)))).trans
      (st 1 (by omega)))).trans (st 2 (by omega)))
  | succ i ih =>
    have q := (F_mono (ih (by omega))).trans (st (3+i) (by omega))
    rw [centre,← tail_step] at q
    rwa [Nat.bodd_succ,Bool.xor_not]

lemma infix_glue {x y z x' z' : List Bool} (a : x' <:+ x) (b : z' <+: z) :
    x' ++ y ++ z' <:+: x ++ y ++ z := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨t,rfl⟩ := b
  exact ⟨s,t,by simp [append_assoc]⟩

lemma seg_prefix {a b c : ℕ} (h : a ≤ b) (i : b ≤ c) : seg a b <+: seg a c :=
  ⟨seg b c,seg_append h i⟩

/-- Both windows follow once a window of each kind occurs at every size. -/
lemma win_of (b0 : Bool) (c : Bool) (n : ℕ)
    (h : ∀ i, i < n+2 → Occ ((seg 2 (u i)).reverse ++ Z false (b0 ^^ i.bodd) ++ seg 2 (u i))) :
    Occ (Win c n) := by
  obtain ⟨i,l,r,e⟩ : ∃ i, n ≤ i ∧ i < n+2 ∧ (b0 ^^ i.bodd) = c := by
    by_cases q : (b0 ^^ n.bodd) = c
    · exact ⟨n,le_rfl,by omega,q⟩
    · refine ⟨n+1,by omega,by omega,?_⟩
      rw [Nat.bodd_succ]; revert q; cases b0 <;> cases n.bodd <;> cases c <;> decide
  have g := Dek.u_ge i
  have p : seg 2 (2+n) <+: seg 2 (u i) := seg_prefix (by omega) (by omega)
  have t := h i r
  rw [e] at t
  exact t.infix (infix_glue (reverse_suffix.2 p) p)

/-! ## From runs of L to the rows -/

lemma forward_left (h : 2 < e) (ev : ∀ i < m, (left^[i] e).bodd = false) :
    ∀ i ≤ m, seg (left^[i] e) (right^[i] e) = seg 2 (endCut i) := by
  have H : ∀ i ≤ m, Match false 0 2 (endCut i) (left^[i] e) (right^[i] e) := by
    intro i hi
    induction i with
    | zero => exact ⟨by simp [endCut,orient,seg_self],rfl⟩
    | succ i ih =>
      have q := ih (by omega)
      have q1 : Match false (0+1) 2 (endCut i) (left^[i] e) (right^[i] e) :=
        ⟨q.word,by simp [phs,ev i (by omega)]⟩
      have p := q1.pad (by decide) (by have := long i; omega)
        (by have := FirstStart.grows h i; omega) (iter_order le_rfl i)
      rw [TailTwo.fixed] at p
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',end_step]
      exact p
  exact fun i hi => (H i hi).word

lemma four_le (h : Elig e) : 4 ≤ e := by
  have := h.two_lt
  by_contra q
  obtain rfl : e = 3 := by omega
  exact absurd h.1 (by decide)

lemma rows_of_left (h : Follows (replicate (n+4) false) e) (c : Bool) : Occ (Win c n) := by
  have h : ∀ i ≤ n+4, Elig (left^[i] e) := (follows_const false _).1 h
  have h0 : Elig e := h 0 (by omega)
  have e4 := four_le h0
  have e2 : 2 < e := by omega
  obtain ⟨x,rfl⟩ : ∃ x, e = x+4 := ⟨e-4,by omega⟩
  have fw := forward_left e2 (m := n+4) fun i hi => (h i hi.le).1
  have p0 : [k (x+3),k (x+2),k (x+1),k x] <+: TailTwo.W (left^[0] (x+4)) :=
    ⟨(pre x).reverse,by simp [TailTwo.W,pre_succ]⟩
  obtain ⟨b0,H⟩ := mirror_words (fun i => TailTwo.W (left^[i] (x+4))) (m := n+4)
    (fun i hi => by
      rw [Function.iterate_succ_apply',W_step (by have := FirstStart.grows e2 i; omega)
        (h i hi.le).1]) p0 (no_111 (x+1))
  rw [show k (x+3) = false from (h 0 (by omega)).2.1] at H
  refine win_of (!b0) c n fun i hi => ?_
  obtain ⟨t,ht⟩ := H i (by omega)
  have f := fw (3+i) (by omega)
  have o := iter_order (le_refl (x+4)) (3+i)
  have hh := high i
  have g := Dek.u_ge i
  have mono : endCut i ≤ endCut (3+i) := by
    have (j : ℕ) : endCut j ≤ endCut (j+1) := by rw [end_step]; have := le_P (endCut j); omega
    exact monotone_nat_of_le_succ this (by omega)
  have q := occ_seg 0 (right^[3+i] (x+4)) (Nat.zero_le _)
  rw [← seg_append (Nat.zero_le _) o,f] at q
  have w : seg 0 (left^[3+i] (x+4)) = t.reverse ++ ((seg 2 (u i)).reverse ++
      Z false (!b0 ^^ i.bodd)) := by
    have := congrArg List.reverse ht
    simp only [TailTwo.W,reverse_append,reverse_reverse,Z_rev] at this
    rw [show seg 0 (left^[3+i] (x+4)) = pre (left^[3+i] (x+4)) from drop_zero,← this,
      Bool.not_xor]
  rw [w] at q
  refine q.infix ?_
  obtain ⟨s,hs⟩ := seg_prefix (a := 2) (show 2 ≤ u i by omega) (hh.trans mono)
  exact ⟨t.reverse,s,by simp [← hs,append_assoc]⟩

/-! ## From runs of R to the rows -/

lemma right_succ {v : ℕ} (o : v.bodd = true) (z : k v = false) :
    right (v+1) = right v+1 ∧ k (right v) = false ∧ P (v+1) = right v := by
  have p : P (v+1) = P v+1 := by rw [P_succ,z]; rfl
  refine ⟨by unfold right; rw [p],?_,p⟩
  unfold right
  rw [← p,k_P,Nat.bodd_succ,o]; rfl

lemma before_right {v : ℕ} (h : 2 < v) (od : ∀ i < m, (right^[i] v).bodd = true) :
    ∀ i ≤ m, seg (left^[i] v) (right^[i] v) = (seg 2 (endCut i)).reverse := by
  have H : ∀ i ≤ m, Match true 0 2 (endCut i) (left^[i] v) (right^[i] v) := by
    intro i hi
    induction i with
    | zero => exact ⟨by simp [endCut,orient,seg_self],rfl⟩
    | succ i ih =>
      have q := ih (by omega)
      have q1 : Match true (0+1) 2 (endCut i) (left^[i] v) (right^[i] v) :=
        ⟨q.word,by simp [phs,od i (by omega),Seeds.flip]⟩
      have p := q1.pad (by decide) (by have := long i; omega)
        (by have := FirstStart.grows h i; omega) (iter_order le_rfl i)
      rw [TailTwo.fixed] at p
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',end_step]
      exact p
  exact fun i hi => (H i hi).word

lemma right_chain {v : ℕ} (h : ∀ i ≤ m, Elig (right^[i] (v+1))) : ∀ i ≤ m,
    right^[i] (v+1) = right^[i] v+1 ∧ (right^[i] v).bodd = true ∧ k (right^[i] v) = false := by
  intro i hi
  induction i with
  | zero =>
    have q := h 0 (by omega)
    refine ⟨rfl,?_,q.2.1⟩
    have := q.1
    change (v+1).bodd = false at this
    rw [Nat.bodd_succ] at this; simpa using this
  | succ i ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨d,z,-⟩ := right_succ b c
    have r : right^[i+1] (v+1) = right^[i+1] v+1 := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',a,d]
    refine ⟨r,?_,by rw [Function.iterate_succ_apply']; exact z⟩
    have := (h (i+1) hi).1
    rw [r,Nat.bodd_succ] at this; simpa using this

lemma F_seg {v w : ℕ} (o : v.bodd = true) : F (seg v w) <+: seg (right v) (P w) := by
  rcases le_or_gt v w with h|h
  · unfold F right
    rw [← o,E_seg h]
    rcases h.lt_or_eq with q|rfl
    · have := P_mono (show v+1 ≤ w from q)
      rw [P_succ] at this
      have := val_pos (k v)
      rw [seg_cons (by omega),drop_one,tail_cons]
    · simp [seg_self]
  · have : seg v w = [] := by apply length_eq_zero_iff.1; rw [length_seg]; omega
    rw [this]
    exact nil_prefix

lemma rows_of_right (h : Follows (replicate (n+4) true) e) (c : Bool) : Occ (Win c n) := by
  have h : ∀ i ≤ n+4, Elig (right^[i] e) := (follows_const true _).1 h
  have h0 : Elig e := h 0 (by omega)
  have e4 := four_le h0
  obtain ⟨v,rfl⟩ : ∃ v, e = v+1 := ⟨e-1,by omega⟩
  have ch := right_chain h
  have bw := before_right (v := v) (by omega) (m := n+4) fun i hi => (ch i hi.le).2.1
  let A : ℕ → List Bool := fun i => seg (right^[i] v) (P^[i] (v+4))
  have p0 : [k v,k (v+1),k (v+2),k (v+3)] <+: A 0 := by
    change _ <+: seg v (v+4)
    rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_self]
  obtain ⟨b0,H⟩ := mirror_words A (m := n+4) (fun i hi => by
      change F (seg _ _) <+: seg _ _
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact F_seg (ch i hi.le).2.1) p0 (by have := no_111 v; tauto)
  rw [show k v = false from (h 0 (by omega)).2.1] at H
  refine win_of b0 c n fun i hi => ?_
  have hi3 := H i (by omega)
  have f := bw (3+i) (by omega)
  have o := iter_order (le_refl v) (3+i)
  have hh := high i
  have g := Dek.u_ge i
  have mono : endCut i ≤ endCut (3+i) := by
    have (j : ℕ) : endCut j ≤ endCut (j+1) := by rw [end_step]; have := le_P (endCut j); omega
    exact monotone_nat_of_le_succ this (by omega)
  have le : right^[3+i] v ≤ P^[3+i] (v+4) := by
    by_contra! q
    have z : A (3+i) = [] := by apply length_eq_zero_iff.1; rw [length_seg]; omega
    rw [z,prefix_nil] at hi3
    simp [Z] at hi3
    revert hi3; split_ifs <;> simp
  have q := occ_seg (left^[3+i] v) (P^[3+i] (v+4)) (o.trans le)
  rw [← seg_append o le,f] at q
  refine q.infix ?_
  obtain ⟨s,hs⟩ := seg_prefix (a := 2) (show 2 ≤ u i by omega) (hh.trans mono)
  obtain ⟨t,ht⟩ := hi3
  change _ = seg _ _ at ht
  exact ⟨s.reverse,t,by rw [← hs,← ht]; simp [append_assoc]⟩

/-! ## From the rows to runs -/

/-- Decoding H after a site that carries 1. -/
lemma parents_left (j : ℕ) : ∀ d, Shift 0 2 (endCut j) d → k (1+d) = false →
    ∃ x, 2 < x ∧ k (x-1) = false ∧ left^[j] x = 2+d ∧ ∀ i < j, (left^[i] x).bodd = false := by
  induction j with
  | zero =>
    exact fun d s z => ⟨2+d,by have := s.pos; omega,by rwa [show 2+d-1 = 1+d by omega],rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro d s z
    obtain ⟨f,g,l,-⟩ := ReturnPads.decode s (by decide : 1 ≤ 2)
      (by have := long j; omega : 2 ≤ endCut j) (by rw [P_two]; decide)
      (by rw [end_step]; omega)
    rw [P_two] at l
    have ev : (2+f).bodd = false := by have := g.bits; simpa [phs] using this.symm
    have kf : k (1+f) = false := by
      by_contra q
      rw [Bool.not_eq_false] at q
      have t := P_succ (1+f)
      rw [show 1+f+1 = 2+f by omega,l,q] at t
      change 3+d = P (1+f)+2 at t
      have r := k_P (1+f)
      rw [show P (1+f) = 1+d by omega,z] at r
      rw [show 2+f = 1+f+1 by omega,Nat.bodd_succ,← r] at ev
      cases ev
    obtain ⟨x,x2,kx,hx,hj⟩ := ih f ⟨g.pos,g.eq,by simp [phs]⟩ kf
    refine ⟨x,x2,kx,?_,fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply',hx]; unfold left; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q|rfl
      · exact hj i q
      · rw [hx]; exact ev

lemma left_run (h : ∀ n, ∃ d, Shift 0 2 (2+n) d ∧ k (1+d) = false) (m : ℕ) :
    ∃ e, Follows (replicate m false) e := by
  obtain ⟨d,s,z⟩ := h (endCut (m+2))
  have lg := long (m+2)
  obtain ⟨x,x2,kx,-,ev⟩ := parents_left (m+2) d (s.inner le_rfl (by omega) (by omega)) z
  have kk : ∀ i ≤ m+1, k (left^[i] x-1) = false := by
    intro i hi
    induction i with
    | zero => exact kx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (letter_left (by have := FirstStart.grows x2 i; omega) (ev i (by omega))
        (ih (by omega))).1
  refine ⟨x,(follows_const false m).2 fun i hi => ?_⟩
  change Elig (left^[i] x)
  refine ⟨ev i (by omega),kk i (by omega),?_⟩
  have t := even_left (e := left^[i] x) (by have := FirstStart.grows x2 i; omega)
  rw [← Function.iterate_succ_apply' left,ev (i+1) (by omega)] at t
  simpa using t.symm

/-- Decoding rev(H) before a site that carries 1. -/
lemma parents_right (j : ℕ) : ∀ a v, seg a v = (seg 2 (endCut j)).reverse → a ≤ v → k v = false →
    ∃ x, k x = false ∧ right^[j] x = v ∧ ∀ i < j, (right^[i] x).bodd = true := by
  induction j with
  | zero => exact fun a v _ _ z => ⟨v,z,rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    intro a v s av z
    have lg := long j
    set S := seg 2 (endCut j) with hS
    have pd : seg 2 (endCut (j+1)) = Breaks.pad false S := by
      have p := padded_word (by decide : 1 ≤ 2) (show 2 ≤ endCut j by omega)
      rw [TailTwo.fixed] at p
      rw [end_step]
      refine p.trans ?_
      have : (endCut j).bodd = S.length.bodd := by
        rw [hS,length_seg,← bodd_sub (show 2 ≤ endCut j by omega)]; exact Bool.false_xor _
      rw [this]; simp [Breaks.pad,hS]
    rw [pd,Breaks.rev_pad] at s
    have len := congrArg List.length s
    have two : (Breaks.pad (!(false ^^ S.length.bodd)) S.reverse).length =
        (E (!(false ^^ S.length.bodd)) S.reverse).length+2 := by simp [Breaks.pad]
    rw [length_seg,two] at len
    obtain ⟨b,rfl⟩ : ∃ b, v = b+1 := ⟨v-1,by omega⟩
    obtain ⟨x0,px,bx,w⟩ := Breaks.decode (by omega) s
    rw [length_reverse] at w
    have E1 := E_seg (Nat.le_add_right x0 S.length)
    rw [w,bx,px] at E1
    have l1 := congrArg List.length E1
    rw [length_seg (a+1)] at l1
    have mono := P_mono (Nat.le_add_right x0 S.length)
    have pv : P (x0+S.length) = b := by omega
    have od : (x0+S.length).bodd = true := by
      rw [Nat.bodd_add,bx]; cases S.length.bodd <;> rfl
    have kv : k (x0+S.length) = false := by
      by_contra q
      rw [Bool.not_eq_false] at q
      have := k_P_succ q
      rw [pv,z,od] at this
      cases this
    obtain ⟨x,kx,hx,hj⟩ := ih x0 _ w (Nat.le_add_right _ _) kv
    refine ⟨x,kx,?_,fun i hi => ?_⟩
    · rw [Function.iterate_succ_apply',hx]; unfold right; rw [pv]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q|rfl
      · exact hj i q
      · rw [hx]; exact od

lemma right_run (h : ∀ n, ∃ a v, a ≤ v ∧ seg a v = (seg 2 (2+n)).reverse ∧ k v = false) (m : ℕ) :
    ∃ e, Follows (replicate m true) e := by
  have lg := long (m+2)
  obtain ⟨a,v,av,s,z⟩ := h (endCut (m+2)-2)
  rw [Nat.add_sub_cancel' (by omega)] at s
  obtain ⟨x,kx,-,od⟩ := parents_right (m+2) a v s av z
  have kk : ∀ i ≤ m+1, k (right^[i] x) = false ∧ right^[i] (x+1) = right^[i] x+1 := by
    intro i hi
    induction i with
    | zero => exact ⟨kx,rfl⟩
    | succ i ih =>
      obtain ⟨p,q⟩ := ih (by omega)
      obtain ⟨r,t,-⟩ := right_succ (od i (by omega)) p
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',q]
      exact ⟨t,r⟩
  refine ⟨x+1,(follows_const true m).2 fun i hi => ?_⟩
  change Elig (right^[i] (x+1))
  obtain ⟨p,q⟩ := kk i (by omega)
  rw [q]
  refine ⟨by rw [Nat.bodd_succ,od i (by omega)]; rfl,p,?_⟩
  rw [(right_succ (od i (by omega)) p).2.2,← Function.iterate_succ_apply' right]
  exact od (i+1) (by omega)

/-! ## The rows of the hull -/

/-- The two-sided row rev(H) w H, with w at the sites 0, …, 4. -/
def row (c : Bool) (j : ℤ) : Bool :=
  if j < 0 then k (1-j).toNat else if j < 5 then (Z false c).getD j.toNat false
  else k (j-3).toNat

open TT OM in
lemma wd_row (c : Bool) (n : ℕ) : wd (row c) (-n) (n+5+n) = Win c n := by
  rw [wd_add,wd_add,Win]
  congr 1
  · congr 1
    · rw [← ofFn_seg]
      refine ext_getElem (by simp [wd]) fun i h1 h2 => ?_
      have hi : i < n := by simpa [wd] using h1
      simp only [wd,List.getElem_ofFn,getElem_reverse,length_ofFn]
      rw [row,ite_eq_left (by omega)]
      congr 1; omega
    · rw [neg_add_cancel]; cases c <;> decide
  · rw [← ofFn_seg,wd]
    congr 1; funext i
    rw [row,ite_eq_right (by push_cast; omega),ite_eq_right (by push_cast; omega)]
    congr 1; push_cast; omega

open TT OM in
theorem row_mem (c : Bool) : row c ∈ FC.Yh ↔ ∀ n, Occ (Win c n) := by
  constructor
  · intro h n
    obtain ⟨p,hp⟩ := h (-n) (n+5+n)
    rw [wd_row] at hp
    have := congrArg List.length hp
    rw [length_seg] at this
    exact ⟨p,by rw [this,Nat.add_sub_cancel_left]; exact hp.symm⟩
  · intro h a n
    let N := a.natAbs+n
    obtain ⟨s,hs⟩ : ∃ s : ℕ, a = -(N : ℤ)+s := ⟨(a+N).toNat,by omega⟩
    have i : wd (row c) a n <:+: Win c N := by
      rw [← wd_row,show N+5+N = s+n+(N+5+N-s-n) by omega,wd_add,wd_add,← hs]
      exact ⟨_,_,rfl⟩
    obtain ⟨p,hp⟩ := (h N).infix i
    rw [length_wd] at hp
    exact ⟨p,hp.symm⟩

/-! ## The equivalence -/

/-- A path with m choices c at its start exists for every m. -/
def Runs (c : Bool) : Prop := ∀ m, ∃ e, Follows (replicate m c) e

def Rows : Prop := ∀ c, row c ∈ FC.Yh

open TT OM in
lemma late (h : Rows) (c : Bool) (n N : ℕ) : ∃ p ≥ N, seg p (p+(Win c n).length) = Win c n := by
  have : Win c n ∈ Lg FC.Yh := ⟨row c,h c,-n,by
    rw [show (Win c n).length = n+5+n by rw [← wd_row,length_wd]]; exact wd_row c n⟩
  exact FS.late_word this N

lemma win_parts {c : Bool} {n p : ℕ} (h : seg p (p+(Win c n).length) = Win c n) :
    seg p (p+n) = (seg 2 (2+n)).reverse ∧ k (p+n) = false ∧ k (p+n+4) = false ∧
      seg (p+n+5) (p+n+5+n) = seg 2 (2+n) := by
  have l : (Win c n).length = n+5+n := by cases c <;> simp [Win,Z,length_seg] <;> omega
  rw [l,show p+(n+5+n) = p+n+5+n by omega,
    ← seg_append (show p ≤ p+n+5 by omega) (by omega),
    ← seg_append (show p ≤ p+n by omega) (by omega),Win] at h
  obtain ⟨h1,h2⟩ := append_inj h (by cases c <;> simp [Z,length_seg])
  obtain ⟨h3,h4⟩ := append_inj h1 (by simp [length_seg])
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
    seg_cons (by omega)] at h4
  refine ⟨h3,?_,?_,h2⟩ <;> cases c <;> simp [Z] at h4 <;> simp [h4]

/-- stopped-runs, section 2: unbounded runs of L, unbounded runs of R, and membership of both rows
[11221] and [12211] in the hull are equivalent. -/
theorem runs_tfae : [Runs false, Runs true, Rows].TFAE := by
  tfae_have 1 → 3 := fun h c => (row_mem c).2 fun n => by
    obtain ⟨e,he⟩ := h (n+4); exact rows_of_left he c
  tfae_have 2 → 3 := fun h c => (row_mem c).2 fun n => by
    obtain ⟨e,he⟩ := h (n+4); exact rows_of_right he c
  tfae_have 3 → 1 := fun h => left_run fun n => by
    obtain ⟨p,hp,q⟩ := late h true n 0
    obtain ⟨-,-,z,s⟩ := win_parts q
    refine ⟨p+n+3,⟨by omega,?_,rfl⟩,by rw [show 1+(p+n+3) = p+n+4 by omega]; exact z⟩
    rw [show 2+(p+n+3) = p+n+5 by omega,show 2+n+(p+n+3) = p+n+5+n by omega,s]
  tfae_have 3 → 2 := fun h => right_run fun n => by
    obtain ⟨p,hp,q⟩ := late h true n 0
    obtain ⟨s,z,-⟩ := win_parts q
    exact ⟨p,p+n,by omega,s,z⟩
  tfae_finish

/-- The rows make every word of H, and its reversal, occur arbitrarily late. -/
lemma rows_late (h : Rows) {a b : ℕ} (ha : 2 ≤ a) (ab : a ≤ b) (N : ℕ) :
    (∃ x ≥ N, seg x (x+(b-a)) = seg a b) ∧ ∃ x ≥ N, seg x (x+(b-a)) = (seg a b).reverse := by
  obtain ⟨p,hp,q⟩ := late h true (b-2) N
  obtain ⟨s,-,-,t⟩ := win_parts q
  rw [Nat.add_sub_cancel' (by omega : 2 ≤ b)] at s t
  have i : seg a b <:+: seg 2 b := ⟨seg 2 a,[],by rw [append_nil,seg_append ha ab]⟩
  have len : (seg 2 b).length = b-2 := length_seg _ _
  constructor
  · obtain ⟨x,hx,w⟩ := Dek.occ_infix (a := p+(b-2)+5) (by rw [len]; exact t) i
    rw [length_seg] at w
    exact ⟨x,by omega,w⟩
  · obtain ⟨x,hx,w⟩ := Dek.occ_infix (a := p) (u := (seg 2 b).reverse)
      (by rw [length_reverse,len]; exact s) (reverse_infix.2 i)
    rw [length_reverse,length_seg] at w
    exact ⟨x,by omega,w⟩

theorem rec_of_rows (h : Rows) : TailRec := by
  intro a b ha ab N
  obtain ⟨x,hx,w⟩ := (rows_late h ha ab N).1
  exact ⟨x,_,hx,Nat.le_add_right _ _,w⟩

/-- Unbounded constant runs imply that H is recurrent. -/
theorem rec_of_runs {c : Bool} (h : Runs c) : TailRec := by
  apply rec_of_rows
  cases c
  · exact (runs_tfae.out 1 3).1 h
  · exact (runs_tfae.out 2 3).1 h

/-- H is recurrent if and only if K is recurrent or the constant runs are unbounded. -/
theorem rec_iff (c : Bool) : TailRec ↔ Recurrent ∨ Runs c := by
  constructor
  · intro h
    by_cases q : ∀ n, ∃ d, Shift 0 2 (2+n) d ∧ k (1+d) = false
    · right
      have l : Runs false := left_run q
      cases c
      · exact l
      · exact (runs_tfae.out 1 2).1 l
    left
    push Not at q
    obtain ⟨n,hn⟩ := q
    intro a b ab N
    obtain ⟨x,y,hx,xy,w⟩ := h 2 (2+(n+b+1)) le_rfl (by omega) (N+3)
    have len := congrArg List.length w
    rw [length_seg,length_seg] at len
    obtain ⟨d,rfl⟩ : ∃ d, x = 2+d := ⟨x-2,by omega⟩
    have s : Shift 0 2 (2+(n+b+1)) d := ⟨by omega,by rw [w.symm]; congr 1; omega,rfl⟩
    have k1 : k (1+d) = true := by
      simpa using hn d (s.inner le_rfl (by omega) (by omega))
    have k2 : k (2+d) = true := (s.letter le_rfl (by omega)).symm.trans (by decide)
    have k0 : k d = false := by
      have := FC.no_222 d
      rw [show d+1 = 1+d by omega,show d+2 = 2+d by omega,k1,k2] at this
      simpa using this
    have full : seg d (d+(2+(n+b+1))) = seg 0 (0+(2+(n+b+1))) := by
      rw [← seg_append (show d ≤ 2+d by omega) (by omega),
        ← seg_append (show 0 ≤ 2 by omega) (show 2 ≤ 0+(2+(n+b+1)) by omega),
        show d+(2+(n+b+1)) = y by omega,w,Nat.zero_add]
      congr 1
      rw [seg_cons (by omega),seg_cons (by omega),show d+1 = 1+d by omega,k0,k1,
        show 1+d+1 = 2+d by omega,seg_self]
      decide
    have t := Dek.seg_sub (S := d) (T := d+(2+(n+b+1))) ab (by omega)
    have r := Dek.seg_sub (S := 0) (T := 0+(2+(n+b+1))) ab (by omega)
    rw [full,← r,Nat.zero_add,Nat.zero_add] at t
    exact ⟨d+a,d+b,by omega,by omega,t⟩
  · rintro (h|h)
    · exact fun a b _ ab => h a b ab
    · exact rec_of_runs h

#print axioms runs_tfae
#print axioms rec_iff
end Kol.Stop
