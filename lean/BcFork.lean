import BcK
import StripUp

/-!
# structure/balanced-columns: long stretches of forks

Public note `results/structure/balanced-columns/NOTE.md`. If one block of K stands at two places
of opposite parity, then going up h rows gives a stretch of cuts all of whose phases of h digits
are forks. So no law and no compactness is needed.

* `lift_pair`: h rows up from such a pair of places.
* `forks_runs`: if K has no parity lock, all phases along arbitrarily long stretches are forks.
* `phase_word`: a phase of h digits determines the h letters after its h-start.
-/

namespace Kol.Bc
open Finset
open Kol.Strips Kol.ReturnPads

/-- One row up. -/
lemma hit_up {h a m d : ℕ} (p : Hit a (a+(2*m+3)) d h) :
    ∃ x e, Hit x (x+m) e (h+1) ∧ a ≤ P x ∧ P (x+m) ≤ a+(2*m+3) := by
  obtain ⟨j1,j2⟩ := BDK.J_spec a
  set j := BDK.J a
  have s := BDK.P_step j
  have w : ∀ m, P (j+1+m) ≤ P (j+1)+2*m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := BDK.P_step (j+1+m); change P (j+1+m+1) ≤ _; omega
  have wm := w m
  obtain ⟨e,q,e1,-⟩ := decode p.1 (a := j+1) (b := j+1+m) (by omega) (by omega) j2 (by omega)
  refine ⟨j+1,e,⟨q,q.bits,?_⟩,j2.le,by omega⟩
  have c := p.atCut (x := P (j+1)) j2.le (by have := P_mono (show j+1 ≤ j+1+m by omega); omega)
  intro z
  rw [phs_succ (h+1) (j+1),phs_succ (h+1) (j+1+e),e1] at z
  exact c.2 (List.cons.inj z).2

/-- h rows up from two places of opposite parity with the same block. -/
theorem lift_pair (h M : ℕ) : ∃ N, ∀ i n d, N ≤ n → Hit i (i+n) d 0 →
    ∃ a e, Hit a (a+M) e h ∧ i ≤ P^[h] a ∧ P^[h] (a+M) ≤ i+n := by
  induction h generalizing M with
  | zero =>
    refine ⟨M,fun i n d hn p => ⟨i,d,⟨p.1.inner le_rfl (by omega) (by omega),p.2⟩,le_rfl,?_⟩⟩
    simp only [Function.iterate_zero,id_eq]; omega
  | succ h ih =>
    obtain ⟨N,hN⟩ := ih (2*M+3)
    refine ⟨N,fun i n d hn p => ?_⟩
    obtain ⟨a,e,q,l,r⟩ := hN i n d hn p
    obtain ⟨x,f,q',l',r'⟩ := hit_up q
    refine ⟨x,f,q',?_,?_⟩ <;> rw [Function.iterate_succ_apply]
    · exact l.trans (P_iter_mono h l')
    · exact (P_iter_mono h r').trans r

lemma hit_zero {i j n : ℕ} (l : i < j) (e : seg i (i+n) = seg j (j+n)) (p : i.bodd ≠ j.bodd) :
    Hit i (i+n) (j-i) 0 := by
  have s : i+(j-i) = j := by omega
  refine ⟨⟨by omega,?_,rfl⟩,rfl,?_⟩
  · rw [s,show i+n+(j-i) = j+n by omega]; exact e
  · rw [s]; simpa [phs] using p

/-- **Stretches of forks**, inside given blocks. -/
theorem forks_in (h M : ℕ) : ∃ N, ∀ i j n, N ≤ n → seg i (i+n) = seg j (j+n) → i.bodd ≠ j.bodd →
    ∃ a, (∀ t < M, phs h (a+t) ∈ branches h) ∧
      ((i ≤ P^[h] a ∧ P^[h] (a+M) ≤ i+n) ∨ (j ≤ P^[h] a ∧ P^[h] (a+M) ≤ j+n)) := by
  obtain ⟨B,hB⟩ := cutoff (h+1)
  obtain ⟨N,hN⟩ := lift_pair h (B+M)
  have one : ∀ i j n, N ≤ n → i < j → seg i (i+n) = seg j (j+n) → i.bodd ≠ j.bodd →
      ∃ a, (∀ t < M, phs h (a+t) ∈ branches h) ∧ i ≤ P^[h] a ∧ P^[h] (a+M) ≤ i+n := by
    intro i j n hn l e p
    obtain ⟨a,d,q,l1,l2⟩ := hN i n _ hn (hit_zero l e p)
    refine ⟨a+B,fun t ht => ?_,l1.trans (P_iter_mono h (by omega)),by rwa [Nat.add_assoc]⟩
    exact split_mem (q.atCut (x := a+B+t) (by omega) (by omega)) (hB _ (by omega)) (hB _ (by omega))
  refine ⟨N,fun i j n hn e p => ?_⟩
  rcases lt_trichotomy i j with l | l | l
  · obtain ⟨a,h1,h2⟩ := one i j n hn l e p; exact ⟨a,h1,Or.inl h2⟩
  · exact absurd (congrArg Nat.bodd l) p
  · obtain ⟨a,h1,h2⟩ := one j i n hn l e.symm p.symm; exact ⟨a,h1,Or.inr h2⟩

/-- **If K has no parity lock**, forks fill arbitrarily long stretches. -/
theorem forks_runs (c : OM.CondI) (h : ℕ) : RunsIn h (branches h) := by
  intro M
  obtain ⟨N,hN⟩ := forks_in h M
  obtain ⟨i,j,e,p⟩ := c N
  obtain ⟨a,h1,-⟩ := hN i j N le_rfl e p
  exact ⟨a,h1⟩

lemma branches_length {h : ℕ} {w : List Bool} (hw : w ∈ branches h) : w.length = h := by
  have m := (mem_inter.mp hw).1
  obtain ⟨x,-,hx⟩ := (recurring.mp (side_iff.mp m)) 0
  have := congrArg List.length hx
  rw [length_phs,child,List.length_append] at this
  simpa using this.symm

/-- **A phase determines the letters after its h-start.** -/
theorem phase_word {x y : ℕ} : ∀ h, phs h x = phs h y →
    seg (P^[h] x) (P^[h] x+h) = seg (P^[h] y) (P^[h] y+h) := by
  intro h
  induction h with
  | zero => intro _; simp [seg_self]
  | succ h ih =>
    intro e
    rw [snoc,snoc] at e
    obtain ⟨e1,e2⟩ := List.append_inj e (by rw [length_phs,length_phs])
    have b : (P^[h] x).bodd = (P^[h] y).bodd := (List.cons.inj e2).1
    have w := ih e1
    set u := P^[h] x
    set v := P^[h] y
    have w1 : seg (P u) (P (u+h)) = seg (P v) (P (v+h)) := by
      rw [← E_seg (Nat.le_add_right _ _),← E_seg (Nat.le_add_right _ _),w,b]
    have mu := P_mono (Nat.le_add_right u h)
    have mv := P_mono (Nat.le_add_right v h)
    have w2 : seg (P u) (P (u+h)+1) = seg (P v) (P (v+h)+1) := by
      rw [seg_snoc mu,seg_snoc mv,w1,k_P,k_P,Nat.bodd_add,Nat.bodd_add,b]
    have g := (RO.P_strictMono).add_le_nat h u
    have l := congrArg List.length w1
    rw [length_seg,length_seg] at l
    have cut : ∀ a n m : ℕ, n ≤ m → (seg a (a+m)).take n = seg a (a+n) := by
      intro a n m hnm
      rw [← seg_append (Nat.le_add_right a n) (show a+n ≤ a+m by omega)]
      exact List.take_left' (by rw [length_seg]; omega)
    have t := congrArg (List.take (h+1)) w2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have gu : P u+h ≤ P (u+h) := by rw [Nat.add_comm,Nat.add_comm u]; exact g
    rw [show P (u+h)+1 = P u+(P (u+h)-P u+1) by omega,
      show P (v+h)+1 = P v+(P (u+h)-P u+1) by omega,cut _ _ _ (by omega),cut _ _ _ (by omega)] at t
    exact t

end Kol.Bc
#print axioms Kol.Bc.lift_pair
#print axioms Kol.Bc.forks_runs
#print axioms Kol.Bc.phase_word
