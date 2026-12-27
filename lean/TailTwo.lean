import SeedDetails

/-! Recurrence of H = K[2,∞) and the first divergent bit at cut 2. -/
namespace Kol.TailTwo
open Kol.Seeds Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.RO

def ExactTwo := ∃ x, 2 < x ∧ ∀ n, phs n x = phs n 2
def endCut (i : ℕ) := right^[i] 2

lemma end_step (i : ℕ) : endCut (i+1) = P (endCut i)+1 :=
  Function.iterate_succ_apply' right i 2

lemma long (i : ℕ) : 2+i ≤ endCut i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [end_step]
    have := le_P (endCut i)
    omega

lemma fixed : left 2 = 2 := by decide

lemma supply (h : TailRec) : Supply 2 2 := by
  intro n
  have t := long n
  obtain ⟨x,y,l,o,e⟩ := h 2 (endCut n) le_rfl (by omega) 3
  obtain ⟨d,p,_,_⟩ := realize (show seg 2 (endCut n) <:+: seg x y from
    ⟨[],[],by simp [e]⟩) (by omega) (by omega) o
  have aux (i r : ℕ) (s : Copy r 2 (endCut i)) : Copy (r+i) 2 2 := by
    induction i generalizing r with
    | zero => exact s
    | succ i ih =>
      have q : Copy (r+1) 2 (endCut i) := by
        apply decode_pad (by decide) (by have := long i; omega)
        rw [fixed]
        rw [end_step] at s; exact s
      rw [show r+i.succ = r+1+i by omega]
      exact ih _ q
  simpa using aux n 0 ⟨d,p⟩

variable {u i : ℕ}

lemma chain (hu : 2 < u) (j n : ℕ) (he : phs (n+j) u = phs (n+j) 2) :
    Match false n 2 (endCut j) (left^[j] u) (right^[j] u) := by
  induction j generalizing n with
  | zero => exact ⟨by simp [endCut,orient,seg_self],he⟩
  | succ j ih =>
    rw [show n+j.succ = n+1+j by omega] at he
    have p := (ih (n+1) he).pad (by decide) (by have := long j; omega)
      (by have := grows hu j; omega) (iter_order le_rfl j)
    rw [fixed] at p
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',end_step]
    exact p

/-- Every later full match at 2 yields exact cut-9 hits arbitrarily far out. -/
lemma late_nine (h : ExactTwo) (N : ℕ) : ∃ x, N ≤ x ∧ ∀ n, phs n x = phs n 9 := by
  obtain ⟨x,hx,t⟩ := h
  have f : Full false 2 (endCut (N+7)) (left^[N+7] x) (right^[N+7] x) :=
    fun n => chain hx _ n (t _)
  obtain ⟨a,b,l,_,_,q⟩ := f.inner (iter_order le_rfl _) (show 2 ≤ 9 by decide) le_rfl
    (by have := long (N+7); omega)
  have := grows hx (N+7)
  exact ⟨a,by omega,fun n => (q n).hist⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
lemma nine_overlap : left^[12+1] 9 + 0 ≤ right^[12] (9+0) := by decide +kernel

open scoped Classical in
theorem exact_positive (h : ExactTwo) : 0 < price := by
  obtain ⟨x,hx,t⟩ := late_nine h (left^[12] 9)
  obtain ⟨i,k,l,r⟩ := cover (by decide) (by decide) nine_overlap hx
  have d : ∃ j, Depth j := ⟨i,by omega,x,Finset.mem_Icc.mpr ⟨l,r⟩,
    fun n => phs n 9,Finset.mem_union_left _ (by simp [direct]),t⟩
  rw [price,dite_eq_left d]
  positivity

#print axioms exact_positive

lemma grow_copy (hu : 2 < u) (h : phs i u = phs i 2) :
    ∃ d, Shift 0 2 (endCut i) d ∧ 2+d = left^[i] u ∧
      (phs (i+1) u = phs (i+1) 2 ↔ (2+d).bodd = Nat.bodd 2) := by
  have p := chain hu i 0 (by simpa using h)
  have z := grows hu i
  have o := iter_order (show u ≤ u by omega) i
  have t := long i
  have len := congrArg List.length p.word
  simp only [orient,Bool.false_eq_true,ite_false,length_seg] at len
  let d := left^[i] u-2
  have dl : 2+d = left^[i] u := by unfold d; omega
  have dr : endCut i+d = right^[i] u := by unfold d; omega
  have s : Shift 0 2 (endCut i) d := by
    refine ⟨by omega,?_,by simp [phs]⟩
    rw [dl,dr]; exact p.word.symm
  refine ⟨d,s,dl,?_⟩
  constructor
  · intro e
    have f := (chain hu i 1 (by rwa [Nat.add_comm])).hist
    change phs 1 (left^[i] u) = phs 1 2 at f
    rw [dl]
    simpa [phs] using f
  · intro bit
    have q : Shift 1 2 (endCut i) d := ⟨s.pos,s.eq,by simp [phs,bit]⟩
    have aux (j n e : ℕ) (p : Shift n 2 (endCut j) e) (a : 2+e = left^[j] u) :
        phs (n+j) u = phs (n+j) 2 := by
      induction j generalizing n e with
      | zero =>
        change 2+e = u at a
        rw [← a]; exact p.bits.symm
      | succ j ih =>
        obtain ⟨f,g,l,_⟩ := decode p (by decide : 1 ≤ 2) (by have := long j; omega : 2 ≤ endCut j)
          (by rw [P_two]; decide) (by rw [end_step]; omega)
        rw [Function.iterate_succ_apply'] at a
        change 2+e = P (left^[j] u)-1 at a
        rw [P_two] at l
        rw [show n+j.succ = n+1+j by omega]
        exact ih _ _ g (P_inj (by omega))
    rw [Nat.add_comm i 1]
    exact aux i 1 d q dl

theorem exact_rec (h : ExactTwo) : TailRec := by
  obtain ⟨u,hu,e⟩ := h
  intro a b ha ab N
  obtain ⟨d,q,l,_⟩ := grow_copy hu (e (N+b))
  have := grows hu (N+b)
  have := long (N+b)
  exact ⟨a+d,b+d,by omega,by omega,(q.inner ha ab (by omega)).eq.symm⟩

theorem opposite (h : TailRec) (no : ¬ ExactTwo) {a b : ℕ} (ha : 2 ≤ a) (ab : a ≤ b) :
    ∃ x, 2 ≤ x ∧ x.bodd = !a.bodd ∧ seg x (x+(b-a)) = seg a b := by
  obtain ⟨d,q⟩ := supply h b
  have hu : 2 < 2+d := Nat.lt_add_of_pos_right q.pos
  have ex : ∃ m, phs m (2+d) ≠ phs m 2 := by
    by_contra! e
    exact no ⟨_,hu,e⟩
  let m := Nat.find ex
  have ne : phs m (2+d) ≠ phs m 2 := Nat.find_spec ex
  have lo : b < m := by
    by_contra! le
    apply ne
    simpa only [take_phs le] using congrArg (List.take m) q.bits.symm
  have same : phs (m-1) (2+d) = phs (m-1) 2 :=
    not_not.mp (Nat.find_min ex (show m-1 < m by omega))
  obtain ⟨e,p,_,crit⟩ := grow_copy hu same
  rw [Nat.sub_add_cancel (by omega)] at crit
  have odd := mt crit.mpr ne
  have := long (m-1)
  refine ⟨a+e,by omega,?_,?_⟩
  · rw [Nat.bodd_add] at odd ⊢
    revert odd
    cases a.bodd <;> cases e.bodd <;> decide
  · rw [show a+e+(b-a) = b+e by omega]
    exact (p.inner ha ab (by omega)).eq.symm

#print axioms supply
#print axioms exact_rec
#print axioms opposite
end Kol.TailTwo
