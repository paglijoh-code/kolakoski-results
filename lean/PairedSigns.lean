import EvenDouble
import HistCount
import TailTwo

/-! paired-signs: two prefix sums at a time along cuts whose first two parities agree. -/
namespace Kol.Pairs.Paired
open List Function Filter Topology Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages
  Kol.EndsTest Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B i j a' b' : ℕ} {s t : ℕ → Bool}

/-- A step is allowed when x and P(x) have the same parity. -/
def Ok (x : ℕ) : Prop := x.bodd = (P x).bodd
/-- The moved cut. -/
def nx (x : ℕ) : ℕ := if x.bodd then P (P x)+1 else P (P x)-1
/-- The first r signs from x are those of s. -/
def Rd (x : ℕ) (s : ℕ → Bool) (r : ℕ) : Prop := ∀ i < r, Ok (nx^[i] x) ∧ (nx^[i] x).bodd = s i
/-- Every finite prefix of s is read at arbitrarily late cuts. -/
def InB (s : ℕ → Bool) : Prop := ∀ r N, ∃ x ≥ N, 2 ≤ x ∧ Rd x s r

lemma nx_gt (hx : 2 ≤ x) : x < nx x := by
  have a := Hist.P_big hx
  have b := Hist.P_big (show 2 ≤ P x by omega)
  unfold nx
  split_ifs <;> omega

lemma Rd.tail (h : Rd x s (r+1)) : Rd (nx x) (fun i => s (i+1)) r := fun i hi => by
  have := h (i+1) (by omega)
  rwa [iterate_succ_apply] at this

/-- B is invariant under dropping the first sign. -/
theorem InB.shift (h : InB s) : InB fun i => s (i+1) := fun r N => by
  obtain ⟨x,l,x2,e⟩ := h (r+1) N
  have := nx_gt x2
  exact ⟨nx x,by omega,by omega,e.tail⟩

/-- B is closed. -/
theorem closed : IsClosed {s | InB s} := by
  refine isClosed_of_closure_subset fun s hs r N => ?_
  have o : IsOpen {t : ℕ → Bool | ∀ i ∈ Finset.range r, t i = s i} := by
    have : {t : ℕ → Bool | ∀ i ∈ Finset.range r, t i = s i} =
        ⋂ i ∈ Finset.range r, {t : ℕ → Bool | t i = s i} := by
      ext t; simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    rw [this]
    refine isOpen_biInter_finset fun i _ => ?_
    have c : Continuous fun t : ℕ → Bool => t i := continuous_apply i
    exact (isOpen_discrete ({s i} : Set Bool)).preimage c
  obtain ⟨t,e,ht⟩ := mem_closure_iff.1 hs _ o fun _ _ => rfl
  obtain ⟨x,l,x2,g⟩ := ht r N
  exact ⟨x,l,x2,fun i hi => ⟨(g i hi).1,(g i hi).2.trans (e i (Finset.mem_range.2 hi))⟩⟩

/-- One sign and q bits after the step determine q+2 bits before it. -/
lemma gain (hx : 1 ≤ x) (hy : 1 ≤ y) (ox : Ok x) (oy : Ok y) (e : x.bodd = y.bodd)
    (h : phs q (nx x) = phs q (nx y)) : phs (q+2) x = phs (q+2) y := by
  have e' : (P x).bodd = (P y).bodd := ox.symm.trans (e.trans oy)
  have px : 1 ≤ P x := hx.trans (le_P x)
  have py : 1 ≤ P y := hy.trans (le_P y)
  have key : phs q (P (P x)) = phs q (P (P y)) := by
    unfold nx at h
    rw [← e] at h
    have qx := px.trans (le_P (P x))
    have qy := py.trans (le_P (P y))
    cases c : x.bodd
    · rw [c] at h
      simp only [Bool.false_eq_true,ite_false] at h
      have := (Dek.phs_step_iff (m := q) (i := P (P y)-1) (j := P (P x)-1)
        (by rw [SQ.k_pred_P px,SQ.k_pred_P py,e'])).2 h
      rwa [Nat.sub_add_cancel qx,Nat.sub_add_cancel qy] at this
    · rw [c] at h
      simp only [ite_true] at h
      exact (Dek.phs_step_iff (by rw [k_P,k_P,e'])).1 h
  rw [show q+2 = q+1+1 from rfl,phs_succ,phs_succ,phs_succ,phs_succ,e,e',key]

/-- r common signs give 2r common bits. -/
theorem bits (hx : 2 ≤ x) (hy : 2 ≤ y) (h : Rd x s r) (g : Rd y s r) :
    phs (2*r) x = phs (2*r) y := by
  induction r generalizing x y s with
  | zero => rfl
  | succ r ih =>
    have p := h 0 (by omega)
    have q := g 0 (by omega)
    have := nx_gt hx
    have := nx_gt hy
    exact gain (by omega) (by omega) p.1 q.1 (p.2.trans q.2.symm)
      (ih (by omega) (by omega) h.tail g.tail)

/-- The centre of a gap 1221 steps to the centre of the second gap after it. -/
lemma centre (g : Shape b a') (g' : Shape (right b) (left a')) (d : IsD b) :
    P (b+2) = right b+2 ∧ Ok (b+2) ∧ nx (b+2) = right (right b)+2 := by
  have o := (kinds g).2.2
  have o' := (kinds g').2.2
  have e : P (b+2) = right b+2 := by have := d.2.1; unfold right; omega
  have r2 : right (right b) = P (right b)+1 := rfl
  have par (n : ℕ) : (n+2).bodd = n.bodd := by rw [Nat.bodd_succ,Nat.bodd_succ,Bool.not_not]
  have even (n : ℕ) : n.bodd = decide (n%2 = 1) := by
    rw [Nat.mod_two_of_bodd]; cases n.bodd <;> rfl
  have both : ((b%2 = 0 ∧ (right b)%2 = 0) ∧ P (right b+2) = P (right b)+4) ∨
      (b%2 = 1 ∧ (right b)%2 = 1) ∧ P (right b+2) = P (right b)+2 := by
    rcases o with ⟨_,p,X⟩ | ⟨_,p,Y⟩ | ⟨X,_⟩ | ⟨Y,_⟩
    · rcases o' with ⟨D,_⟩ | ⟨D,_⟩ | ⟨_,p',_⟩ | ⟨Y,_⟩
      · exact (not_DX D X).elim
      · exact (not_DX D X).elim
      · exact Or.inl ⟨⟨p,p'⟩,X.2.1⟩
      · exact (not_XY X Y).elim
    · rcases o' with ⟨D,_⟩ | ⟨D,_⟩ | ⟨X,_⟩ | ⟨_,p',_⟩
      · exact (not_DY D Y).elim
      · exact (not_DY D Y).elim
      · exact (not_XY X Y).elim
      · exact Or.inr ⟨⟨p,p'⟩,Y.2.1⟩
    · exact (not_DX d X).elim
    · exact (not_DY d Y).elim
  refine ⟨e,?_,?_⟩
  · unfold Ok
    rw [e,par,par,even,even]
    rcases both with h | h
    · rw [h.1.1,h.1.2]
    · rw [h.1.1,h.1.2]
  · unfold nx
    rw [e,par,even,r2]
    rcases both with h | h
    · rw [h.1.1,h.2]; rfl
    · rw [h.1.1,h.2]; rfl

/-- Words of a finite list that recur on s begin a member of B. -/
lemma recur {w : List Bool} (hx : 2 ≤ x) (h : ∀ r, Rd x s r)
    (rep : ∀ N, ∃ i ≥ N, ∀ j < w.length, s (i+j) = w.getD j false) :
    ∃ t, InB t ∧ ∀ j < w.length, t j = w.getD j false := by
  choose f hf e using rep
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have UT : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨t,-,ht⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n j => s (f n+j)) (by simp)
  have ht' : Tendsto (fun n j => s (f n+j)) U (𝓝 t) := ht
  have co (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), s (f n+j) = t j := by
    have := (tendsto_pi_nhds.1 ht') j
    exact this (isOpen_discrete ({t j} : Set Bool) |>.mem_nhds rfl)
  have grow : ∀ i, x+i ≤ nx^[i] x := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [iterate_succ_apply']; have := nx_gt (show 2 ≤ nx^[i] x by omega); omega
  refine ⟨t,fun r N => ?_,fun j hj => ?_⟩
  · have all : ∀ᶠ n in (U : Filter ℕ), ∀ j ∈ Finset.range r, s (f n+j) = t j :=
      (Finset.eventually_all _).2 fun j _ => co j
    have big : ∀ᶠ n in (U : Filter ℕ), N ≤ n := UT (eventually_ge_atTop N)
    obtain ⟨n,h1,h2⟩ := (all.and big).exists
    have g := grow (f n)
    have := hf n
    refine ⟨nx^[f n] x,by omega,by omega,fun i hi => ?_⟩
    rw [← iterate_add_apply,Nat.add_comm i]
    have := h (f n+i+1) (f n+i) (by omega)
    exact ⟨this.1,this.2.trans (h1 i (Finset.mem_range.2 hi))⟩
  · obtain ⟨n,hn⟩ := (co j).exists
    rw [← hn]; exact e n j hj

/-- The word w does not occur in s. -/
def Avoids (s : ℕ → Bool) (w : List Bool) : Prop :=
  ∀ i, ¬ ∀ j < w.length, s (i+j) = w.getD j false
/-- B is given by a finite list of nonempty forbidden words. -/
def FiniteType : Prop := ∃ F : Finset (List Bool), (∀ w ∈ F, w ≠ []) ∧
  ∀ s, InB s ↔ ∀ w ∈ F, Avoids s w

/-- First claim. -/
theorem claim (R : Rows Strong B) (T : FiniteType) : ∃ N, ∀ x ≥ N, Strong x (x+1) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 1
    exact ⟨Z,fun x hx => h _ _ hx (Nat.le_succ _) (by omega)⟩
  obtain ⟨M,G⟩ := good A sup_strong R
  obtain ⟨N,hN⟩ := G.between
  refine ⟨N,fun x hx => ?_⟩
  by_contra no
  obtain ⟨a,b,a',b',h,l,lo,hi⟩ := hN x hx
  have i0 := h.after sup_strong G l lo (by omega) no
  have pos : b < a' := by omega
  -- a gap 1221
  obtain ⟨a,b,a',b',h,l,pos,D⟩ : ∃ a b a' b', Nx Strong a b a' b' ∧ M ≤ a ∧ b < a' ∧ IsD b := by
    have s := (run_on G h l pos 0).2.2
    have q := run_on G h l pos 1
    have k1 := (kinds q.2.2).1
    rcases (kinds s).2.2 with ⟨d,_⟩ | ⟨d,_⟩ | ⟨_,_,d⟩ | ⟨_,_,d⟩
    · exact ⟨a,b,a',b',h,l,pos,d⟩
    · exact ⟨a,b,a',b',h,l,pos,d⟩
    · exact ⟨_,_,_,_,q.1,q.2.1,by omega,d⟩
    · exact ⟨_,_,_,_,q.1,q.2.1,by omega,d⟩
  have run := run_on G h l pos
  have isd := fun i => (follow G h l pos D (2*i)).2.2 (by omega)
  have step (i : ℕ) := centre (run (2*i)).2.2
    (by have := (run (2*i+1)).2.2; rwa [iterate_succ_apply',iterate_succ_apply'] at this) (isd i)
  have orb : ∀ i, nx^[i] (b+2) = right^[2*i] b+2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply',ih,(step i).2.2,show 2*(i+1) = 2*i+1+1 by omega,
        iterate_succ_apply',iterate_succ_apply']
  let s : ℕ → Bool := fun i => (nx^[i] (b+2)).bodd
  have rd : ∀ r, Rd (b+2) s r := fun r i _ => ⟨by rw [orb]; exact (step i).2.1,rfl⟩
  obtain ⟨F,ne,hF⟩ := T
  have late : ∀ w ∈ F, ∃ N, ∀ i ≥ N, ¬ ∀ j < w.length, s (i+j) = w.getD j false := by
    intro w hw
    by_contra! rep
    obtain ⟨t,ht,e⟩ := recur (by omega) rd rep
    exact (hF t).1 ht w hw 0 fun j hj => by rw [Nat.zero_add]; exact e j hj
  choose! f hf using late
  let I := F.sup f
  have mem : InB fun i => s (I+i) := by
    refine (hF _).2 fun w hw i g => hf w hw (I+i) ?_ fun j hj => ?_
    · exact (Finset.le_sup hw).trans (Nat.le_add_right _ _)
    · rw [Nat.add_assoc]; exact g j hj
  let x := right^[2*I] b+2
  have x2 : 2 ≤ x := Nat.le_add_left _ _
  have rx : ∀ r, Rd x (fun i => s (I+i)) r := fun r i _ => by
    have := rd (I+i+1) (I+i) (by omega)
    rw [Nat.add_comm I i,iterate_add_apply,orb I] at this
    show _ ∧ _ = s (I+i)
    rw [Nat.add_comm I i]; exact this
  -- supply at the image, inside the next gap
  have str : Strong (P x) (P x+1) := by
    intro q N
    obtain ⟨y,ly,y2,ry⟩ := mem (q+1) (N+P x+1)
    have e := bits x2 y2 (rx (q+1)) ry
    have e' : phs (q+1) x = phs (q+1) y := by
      rw [Hist.phs_iff] at e ⊢
      exact fun j hj => e j (by omega)
    rw [phs_succ,phs_succ,List.cons.injEq] at e'
    have := le_P y
    have eq : P x+(P y-P x) = P y := by omega
    refine ⟨P y-P x,by omega,by omega,?_,by rw [eq]; exact e'.2⟩
    rw [show P x+1+(P y-P x) = P y+1 by omega,eq,seg_single,seg_single,k_P,k_P,e'.1]
  have C := run (2*I+1)
  have K := (kinds C.2.2).1
  have e : P x = right^[2*I+1] b+2 := (step I).1.trans
    (congrArg (·+2) (iterate_succ_apply' right (2*I) b).symm)
  exact C.1.cut sup_strong A (Nat.le_succ _) (by change _ < P x+1; rw [e]; omega)
    (by rw [e,K]; omega) (by have := C.1.1.1; have := C.1.1.2.1; rw [e]; omega) str

/-! Zero signs. -/

def zero : ℕ → Bool := fun _ => false

/-- A zero step ends in the middle of a double 22 followed by a 1. -/
lemma middle22 (hx : 2 ≤ x) (o : Ok x) (e : x.bodd = false) :
    k (nx x) = true ∧ k (nx x+1) = false ∧ nx x+1 = P (P x) := by
  have a := le_P x
  have b := le_P (P x)
  have n : nx x = P (P x)-1 := by unfold nx; rw [e]; rfl
  have m : nx x+1 = P (P x) := by omega
  refine ⟨?_,?_,m⟩
  · rw [n,SQ.k_pred_P (by omega),← o,e]; rfl
  · rw [m,k_P,← o,e]

/-- Two λ steps from the right end of 1221 go to the next right end. -/
lemma two_left (hx : 2 ≤ x) (e : x.bodd = false) (c : k x = true ∧ k (x+1) = false) :
    left (x+2) = P x+2 ∧ left (left (x+2)) = nx x+2 := by
  have s1 : P (x+1) = P x+val (k x) := P_succ _
  have s2 : P (x+2) = P (x+1)+val (k (x+1)) := P_succ _
  rw [c.1] at s1
  rw [c.2] at s2
  have v1 : val true = 2 := rfl
  have v2 : val false = 1 := rfl
  have l1 : left (x+2) = P x+2 := by unfold left; omega
  have k0 : k (P x) = false := (k_P x).trans e
  have k1 : k (P x+1) = false := (k_P_succ c.1).trans e
  have t1 : P (P x+1) = P (P x)+val (k (P x)) := P_succ _
  have t2 : P (P x+2) = P (P x+1)+val (k (P x+1)) := P_succ _
  rw [k0] at t1
  rw [k1] at t2
  refine ⟨l1,?_⟩
  rw [l1]
  have n : nx x = P (P x)-1 := by unfold nx; rw [e]; rfl
  have a := le_P x
  have b := le_P (P x)
  unfold left
  omega

lemma evens (hx : 2 ≤ x) (h : Rd x zero r) (c : k x = true ∧ k (x+1) = false) :
    ∀ i < 2*r, (left^[i] (x+2)).bodd = false := by
  induction r generalizing x with
  | zero => intro i hi; omega
  | succ r ih =>
    have z := h 0 (by omega)
    have o : Ok x := z.1
    have e : x.bodd = false := z.2
    obtain ⟨t1,t2⟩ := two_left hx e c
    have m := middle22 hx o e
    have par (n : ℕ) : (n+2).bodd = n.bodd := by rw [Nat.bodd_succ,Nat.bodd_succ,Bool.not_not]
    intro i hi
    match i with
    | 0 => exact (par x).trans e
    | 1 => change (left (x+2)).bodd = false; rw [t1,par,← o,e]
    | i+2 =>
      rw [iterate_succ_apply,iterate_succ_apply,t2]
      have := nx_gt hx
      exact ih (by omega) h.tail ⟨m.1,m.2.1⟩ i (by omega)

/-- Equal parities along λ give equal bits. -/
lemma left_bits (r : ℕ) : ∀ x y, 1 ≤ x → 1 ≤ y →
    (∀ i < r, (left^[i] x).bodd = (left^[i] y).bodd) → 2 ≤ x → 2 ≤ y → phs r x = phs r y := by
  induction r with
  | zero => intro x y _ _ _ _ _; rfl
  | succ r ih =>
    intro x y x1 y1 h x2 y2
    have e : x.bodd = y.bodd := h 0 (by omega)
    have a := Hist.P_big x2
    have b := Hist.P_big y2
    have q := ih (left x) (left y) (by unfold left; omega) (by unfold left; omega)
      (fun i hi => by rw [← iterate_succ_apply,← iterate_succ_apply]; exact h (i+1) (by omega))
      (by unfold left; omega) (by unfold left; omega)
    have := (Dek.phs_step_iff (m := r) (i := P y-1) (j := P x-1)
      (by rw [SQ.k_pred_P y1,SQ.k_pred_P x1,e])).2 q
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at this
    rw [phs_succ,phs_succ,e,this]

/-- Long even λ chains make the tail recurrent (three-predecessors, §6.3, Step 1). -/
theorem step_one (h : ∀ r, ∃ u ≥ 3, ∀ i < r, (left^[i] u).bodd = false) : TailRec := by
  intro a b ha ab N
  obtain ⟨u,hu,e⟩ := h (N+b)
  have fix : ∀ i, left^[i] 2 = 2 := fun i => iterate_fixed TailTwo.fixed i
  have p : phs (N+b) u = phs (N+b) 2 := left_bits _ _ _ (by omega) (by omega)
    (fun i hi => by rw [e i hi,fix]; rfl) (by omega) le_rfl
  obtain ⟨d,q,l,_⟩ := TailTwo.grow_copy (by omega) p
  have := grows (by omega : 2 < u) (N+b)
  have := TailTwo.long (N+b)
  exact ⟨a+d,b+d,by omega,by omega,(q.inner ha ab (by omega)).eq.symm⟩

/-- Second claim: arbitrarily long strings of zero signs make K₃K₄… recurrent. -/
theorem zeros (h : ∀ r, ∃ x ≥ 2, Rd x zero r) : TailRec := by
  refine step_one fun r => ?_
  obtain ⟨x,hx,e⟩ := h (r+1)
  have z := e 0 (by omega)
  have m := middle22 hx z.1 z.2
  have := nx_gt hx
  exact ⟨nx x+2,by omega,fun i hi => evens (by omega) e.tail ⟨m.1,m.2.1⟩ i (by omega)⟩
theorem zero_mem (h : InB zero) : TailRec :=
  zeros fun r => by obtain ⟨x,-,x2,e⟩ := h r 0; exact ⟨x,x2,e⟩

#print axioms claim
#print axioms zeros
#print axioms zero_mem
#print axioms closed
end Kol.Pairs.Paired
