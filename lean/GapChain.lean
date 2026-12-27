import Roots
import GapWords

/-! signed-gaps: a chain of consecutive pairs has nonpositive gaps from some age on, or its gap
word is eventually one of 1221, 2211 and 1122. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Finset
variable {a b c d x y z r q n m N M B t i j u v a' b' c' d' : ℕ} {S : ℕ → ℕ → Prop}

/-- The parity itinerary under right determines the history. -/
lemma itinerary (r : ℕ) : ∀ x y, (∀ s, (right^[s] x).bodd = (right^[s] y).bodd) →
    phs r x = phs r y := by
  induction r with
  | zero => intro x y _; rfl
  | succ r ih =>
    intro x y h
    have e : x.bodd = y.bodd := h 0
    have q := ih (right x) (right y) fun s => by
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
      exact h (s+1)
    have l : k (P x) = k (P y) := by rw [k_P,k_P,e]
    rw [phs_succ,phs_succ,e,(Dek.phs_step_iff l).mp q]

lemma right_far' (x s : ℕ) : x+s ≤ right^[s] x := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have := le_P (right^[s] x)
    unfold right at *
    omega

/-- Orbits whose next sites all fail strong supply have no eventually periodic itinerary. -/
theorem nonperiodic (h : ∀ s, ¬ Strong (right^[s] x) (right^[s] x+1)) (hp : 1 ≤ q) (T : ℕ) :
    ¬ ∀ t ≥ T, (right^[t+q] x).bodd = (right^[t] x).bodd := by
  intro per
  let y (m : ℕ) := right^[T+m*q] x
  have mult (m t : ℕ) (ht : T ≤ t) : (right^[t+m*q] x).bodd = (right^[t] x).bodd := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show t+(m+1)*q = t+m*q+q by ring,per _ (by omega),ih]
  have same (m n r : ℕ) : phs r (y m) = phs r (y n) := by
    apply itinerary
    intro s
    unfold y
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
      show s+(T+m*q) = T+s+m*q by omega,show s+(T+n*q) = T+s+n*q by omega,
      mult m _ (by omega),mult n _ (by omega)]
  have far (m : ℕ) : m ≤ y m := by
    have a := right_far' x (T+m*q)
    have b := Nat.le_mul_of_pos_right m hp
    show m ≤ right^[T+m*q] x
    omega
  have pick : ∃ e, ∀ M, ∃ m ≥ M, k (y m) = e := by
    by_contra! g
    obtain ⟨M,hM⟩ := g true
    obtain ⟨N,hN⟩ := g false
    have a := hM (M+N) (by omega)
    have b := hN (M+N) (by omega)
    cases e : k (y (M+N)) <;> simp_all
  obtain ⟨e,he⟩ := pick
  obtain ⟨m,_,hm⟩ := he 0
  apply h (T+m*q)
  apply (far_strong (Nat.le_succ _)).mp
  intro r N
  obtain ⟨n,hn,l⟩ := he N
  refine ⟨y n,hn.trans (far n),?_,same n m r⟩
  have one : (right^[T+m*q] x).succ-right^[T+m*q] x = 1 := by omega
  rw [one]
  show seg (y n) (y n+1) = seg (y m) (y m+1)
  rw [seg_single,seg_single,l,hm]

lemma ok_seg (n x : ℕ) : Gap.ok (seg x (x+n)) = true := by
  induction n generalizing x with
  | zero => simp [seg_self,Gap.ok]
  | succ n ih =>
    match n,ih with
    | 0,_ => simp [seg_single,Gap.ok]
    | 1,_ =>
      rw [seg_cons (by omega),show x+(1+1) = x+1+1 by omega,seg_single]
      rfl
    | n+2,ih =>
      have t := ih (x+1)
      rw [show x+1+(n+2) = x+(n+2+1) by omega] at t
      rw [seg_cons (by omega)]
      rw [seg_cons (by omega),seg_cons (by omega)] at t ⊢
      have a := no_111 x
      have b := no_222 x
      simp only [Gap.ok,Bool.and_eq_true] at t ⊢
      refine ⟨?_,t⟩
      rw [show x+1+1 = x+2 by omega]
      revert a b
      cases k x <;> cases k (x+1) <;> cases k (x+2) <;> decide

/-- The next gap word. -/
lemma gap_step (uv : u < v) :
    seg (right u) (left v) = Gap.step u.bodd (seg u v) := by
  have p := P_lt_iff.mpr uv
  unfold Gap.step
  rw [E_seg uv.le]
  rcases Nat.eq_or_lt_of_le (show P u+1 ≤ P v by omega) with e | l
  · unfold right left
    rw [← e,seg_single]
    show seg (P u+1) (P u+1-1) = []
    apply List.length_eq_zero_iff.mp
    rw [length_seg]
    omega
  · have s := seg_snoc (show P u+1 ≤ P v-1 by omega)
    rw [Nat.sub_add_cancel (by omega)] at s
    rw [seg_cons p,s,List.tail_cons,List.dropLast_concat]
    rfl

/-- What a late pair looks like. -/
def Shape (b a' : ℕ) := (seg b a' = Gap.D ∨ seg b a' = Gap.X ∨ seg b a' = Gap.Y) ∧
  (seg (right b) (left a') = Gap.D ∨ seg (right b) (left a') = Gap.X ∨
    seg (right b) (left a') = Gap.Y)

/-- The facts used by the local arguments, for all consecutive pairs from one age on. -/
structure Good (S : ℕ → ℕ → Prop) (M : ℕ) : Prop where
  four : 4 ≤ M
  pad : ∀ {a b a' b'}, Nx S a b a' b' → M ≤ a → Nx S (left a) (right b) (left a') (right b')
  long : ∀ {a b}, Mx S a b → M ≤ a → a+2 ≤ b
  shape : ∀ {a b a' b'}, Nx S a b a' b' → M ≤ a → a' ≤ b ∨ Shape b a'
  between : ∃ N, ∀ x ≥ N, ∃ a b a' b', Nx S a b a' b' ∧ M ≤ a ∧ a ≤ x ∧ x < a'

section
variable (A : ¬ Supply 3 3) (H : Sup S)
include A H

/-- Late gaps are bounded. -/
lemma Nx.width (R : Rows S B) (h : Nx S a b a' b') (lo : Kol.u (3*B+3) ≤ b) :
    a' < b+(2*B+2) := by
  classical
  by_contra! big
  have b2 : 2 ≤ b := by have := u_ge (3*B+3); omega
  obtain ⟨i,l,g⟩ := row_ex b2
  have hi : 3*B+3 ≤ i := by
    by_contra! w
    have := row_mono (show i+1 ≤ 3*B+3 by omega)
    omega
  have len (j : ℕ) (hj : 3*B+3 ≤ j) : Kol.u j+(B+1) ≤ Kol.u (j+1) := by
    have := row_length j
    have := row_mono (Nat.le_succ j)
    omega
  have b4 : 4 ≤ b := h.1.1.trans h.1.2.1
  have bad (j s : ℕ) (e : Kol.u j ≤ s) (f : s+(B+1) ≤ Kol.u (j+1)) (p : b ≤ s)
      (w : s+(B+1) ≤ a') : False := by
    let F := (range (B+1)).image fun q => (s+q,s+q+1)
    have mem {p : ℕ × ℕ} (h : p ∈ F) : ∃ q, q < B+1 ∧ p = (s+q,s+q+1) := by
      obtain ⟨q,hq,e⟩ := mem_image.mp h
      exact ⟨q,mem_range.mp hq,e.symm⟩
    have c := R j F ⟨
      fun p hp => by obtain ⟨q,_,rfl⟩ := mem hp; exact Nat.lt_succ_self _,
      fun p hp => by obtain ⟨q,_,rfl⟩ := mem hp; exact e.trans (Nat.le_add_right _ _),
      fun p hp => by
        obtain ⟨q,_,rfl⟩ := mem hp
        show s+q+1 ≤ _
        omega,
      fun p hp => by
        obtain ⟨q,_,rfl⟩ := mem hp
        exact h.cut H A (Nat.le_succ _) (by omega) (by omega) (by omega),
      fun p hp p' hp' ne => by
        obtain ⟨q,_,rfl⟩ := mem hp
        obtain ⟨q',_,rfl⟩ := mem hp'
        have : q ≠ q' := fun e => ne (by rw [e])
        show s+q+1 ≤ s+q' ∨ s+q'+1 ≤ s+q
        omega⟩
    unfold F at c
    rw [card_image_of_injOn (fun q _ q' _ e => by have := (Prod.mk.inj e).1; omega),
      card_range] at c
    omega
  by_cases w : b+(B+1) ≤ Kol.u (i+1)
  · exact bad i b l w le_rfl (by omega)
  · have := len (i+1) (by omega)
    exact bad (i+1) (Kol.u (i+1)) le_rfl this (by omega) (by omega)

theorem gap_chain (R : Rows S B) (h : ∀ t, It S c d c' d' t) :
    ∃ T, ∀ t ≥ T, left^[t] c' ≤ right^[t] d ∨ Shape (right^[t] d) (left^[t] c') := by
  by_cases neg : ∃ t, left^[t] c' ≤ right^[t] d
  · obtain ⟨T,e⟩ := neg
    refine ⟨T,fun t ht => Or.inl ?_⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction s with
    | zero => exact e
    | succ s ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']
      have := P_mono ih
      unfold left right at *
      omega
  push Not at neg
  let T := Kol.u (3*B+3)
  let w (t : ℕ) := seg (right^[T+t] d) (left^[T+t] c')
  have len (t : ℕ) : (w t).length = left^[T+t] c'-right^[T+t] d := length_seg _ _
  have next (t : ℕ) : w (t+1) = Gap.step (right^[T+t] d).bodd (w t) := by
    unfold w
    rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact gap_step (neg _)
  have good (t : ℕ) : Gap.ok (w t) = true := by
    have := ok_seg (left^[T+t] c'-right^[T+t] d) (right^[T+t] d)
    rwa [Nat.add_sub_of_le (neg _).le] at this
  have res := Gap.evolve next good (fun t => by have := neg (T+t); rw [len]; omega) (2*B+2)
    (fun t => by
      have a := right_far' d (T+t)
      have := (h (T+t)).width A H R (by omega)
      rw [len]; omega)
    (fun t g => by
      rw [len] at g ⊢
      rw [len,← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']
      have p1 := SQ.P_add3 (right^[T+t] d)
      have p2 := SQ.P_add3 (right^[T+t] d+3)
      have p3 := SQ.P_add3 (right^[T+t] d+3+3)
      have p4 := SQ.P_add_ge (show right^[T+t] d+3+3+3 ≤ left^[T+t] c' by omega)
      unfold left right at *
      omega)
  rcases res with ⟨U,hU⟩ | ⟨U,hU⟩
  · refine ⟨T+U,fun t ht => Or.inr ⟨?_,?_⟩⟩
    · have := hU (t-T) (by omega)
      unfold w at this
      rwa [show T+(t-T) = t by omega] at this
    · have := hU (t-T+1) (by omega)
      unfold w at this
      rwa [show T+(t-T+1) = t+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at this
  · refine (nonperiodic (x := d) (q := 2) (fun s st => ?_) (by omega) (T+U) fun t ht => ?_).elim
    · have n := h s
      have d4 : 4 ≤ right^[s] d := n.1.1.trans n.1.2.1
      exact n.cut H A (Nat.le_succ _) (Nat.lt_succ_self _) (neg s) d4
        (H.strong _ _ (Nat.le_succ _) st)
    · have := hU (t-T) (by omega)
      rwa [show T+(t-T+2) = t+2 by omega,show T+(t-T) = t by omega] at this

theorem good (R : Rows S B) : ∃ M, Good S M := by
  obtain ⟨N,hN⟩ := roots A H R
  obtain ⟨M,hM⟩ := uniform A H hN (fun _ b a' _ => a' ≤ b ∨ Shape b a') fun c d c' d' h =>
    gap_chain A H R h
  obtain ⟨L,hL⟩ := between A H R
  obtain ⟨p,q,g⟩ := some_max A H R
  let K := M+N+4
  have p4 := g.1
  refine ⟨K,by omega,fun h l => h.pad A H hN (by omega),fun {a b} h l => ?_,
    fun h l => hM _ _ _ _ h (by omega),⟨L+left^[K] p,fun x hx => ?_⟩⟩
  · by_contra! w
    have := hN a ⟨b,h,by omega⟩
    omega
  · obtain ⟨a,b,a',b',h,ax,xa⟩ := hL x (by omega)
    refine ⟨a,b,a',b',h,?_,ax,xa⟩
    have s := left_iter_ge (show 3 ≤ p by omega) K
    rcases h.2.2.2 _ _ (g.iter A H K) with e | e <;> omega

end
#print axioms nonperiodic
#print axioms Nx.width
#print axioms gap_chain
#print axioms good
end Kol.Pairs
