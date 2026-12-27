import PairedSigns
import LossGap

/-! gap-orbits and changed-flanks: long constant parity runs of a padded cut make K₃K₄… recurrent. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d x y z r q n m N M B i j u v a' b' : ℕ} {S : ℕ → ℕ → Prop}

/-- Recurrence of K₃K₄… supplies cut 3. -/
theorem tail_three (h : TailRec) : Supply 3 3 := by
  refine (hit_supply le_rfl).1 fun r => ?_
  have f := (full_far (le_refl 3) (le_refl 3) r 0).1
    (tail_far h (by have := left_iter_ge (le_refl 3) r; omega) (pads_le le_rfl r))
  obtain ⟨c,l,p⟩ := f 4
  exact ⟨c,by omega,by rwa [Nat.zero_add] at p⟩

/-- The letters before cut v, read backwards, begin with K₃…K_c. -/
def Rv (v c : ℕ) := 2 ≤ c ∧ c-2 ≤ v ∧ (seg (v-(c-2)) v).reverse = seg 2 c

lemma Rv.at (h : Rv v c) (hi : 2+i < c) : k (v-1-i) = k (2+i) := by
  obtain ⟨c2,l,e⟩ := h
  have q := congrArg (fun w : List Bool => w[i]?) e
  have e1 : v = v-(c-2)+(c-2) := by omega
  have e2 : c = 2+(c-2) := by omega
  have L : (seg (v-(c-2)) v).length = c-2 := by rw [length_seg]; omega
  rw [List.getElem?_reverse (by omega),L] at q
  have s1 : seg (v-(c-2)) v = (List.range (c-2)).map fun t => k (v-(c-2)+t) := by
    conv_lhs => rw [e1,Nat.add_sub_cancel]
    exact SQ.seg_eq_map _ _
  have s2 : seg 2 c = (List.range (c-2)).map fun t => k (2+t) := by
    conv_lhs => rw [e2]
    exact SQ.seg_eq_map _ _
  rw [s1,s2,List.getElem?_map,List.getElem?_map,List.getElem?_range (by omega),
    List.getElem?_range (by omega)] at q
  simp only [Option.map_some,Option.some.injEq] at q
  rwa [show v-(c-2)+(c-2-1-i) = v-1-i by omega] at q

lemma Rv.step (h : Rv v c) (o : v.bodd = true) : Rv (right v) (P c) := by
  obtain ⟨c2,l,e⟩ := h
  have g := SQ.P_add_ge (show v-(c-2) ≤ v by omega)
  have P2 : P 2 = 3 := by decide
  have m := P_mono c2
  have len : (seg (v-(c-2)) v).length = c-2 := by rw [length_seg]; omega
  have body : (seg (P (v-(c-2))) (P v)).reverse = seg 3 (P c) := by
    rw [← E_seg (show v-(c-2) ≤ v by omega),reverse_E,e,len]
    have : ((v-(c-2)).bodd ^^ !(c-2).bodd) = (2 : ℕ).bodd := by
      have q : (v-(c-2)+(c-2)).bodd = true := by rw [Nat.sub_add_cancel l]; exact o
      rw [Nat.bodd_add] at q
      revert q
      cases (v-(c-2)).bodd <;> cases (c-2).bodd <;> decide
    rw [this,E_seg c2,P2]
  have L := congrArg List.length body
  rw [List.length_reverse,length_seg,length_seg] at L
  have pv := P_mono (Nat.sub_le v (c-2))
  refine ⟨by omega,by unfold right; omega,?_⟩
  have lo : right v-(P c-2) = P (v-(c-2)) := by unfold right; omega
  rw [lo]
  show (seg _ (P v+1)).reverse = _
  rw [seg_snoc pv,List.reverse_append,body,k_P,o,seg_cons (show 2 < P c by omega)]
  rfl

lemma Rv.iter (h : ∀ i < r, (right^[i] v).bodd = true) : Rv (right^[r] v) (P^[r] 2) := by
  induction r with
  | zero =>
    refine ⟨le_rfl,Nat.zero_le _,?_⟩
    show (seg (v-0) v).reverse = seg 2 2
    rw [Nat.sub_zero,seg_self,seg_self]; rfl
  | succ r ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (ih fun i hi => h i (by omega)).step (h r (Nat.lt_succ_self r))

lemma two_iter (r : ℕ) : r+2 ≤ P^[r] 2 := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [iterate_succ_apply']
    have := P_add_ge2 ih
    omega
where
  P_add_ge2 {r x : ℕ} (h : r+2 ≤ x) : r+3 ≤ P x := by
    have a := SQ.P_add_ge (show 2 ≤ x by omega)
    have b : P 2 = 3 := by decide
    omega

/-- Long odd ρ chains make the tail recurrent. -/
theorem odd_runs (h : ∀ r, ∃ u, ∀ i < r, (right^[i] u).bodd = true) : TailRec := by
  apply tail_iff.mp
  intro b hb N
  have get : ∀ T, ∃ v ≥ T, ∃ c ≥ T, Rv v c := by
    intro T
    obtain ⟨u,hu⟩ := h T
    exact ⟨_,by have := right_far' u T; omega,_,by have := two_iter T; omega,Rv.iter hu⟩
  obtain ⟨v,hv,c,hc,R⟩ := get (b+3)
  obtain ⟨v',hv',c',hc',R'⟩ := get (v+N+3)
  refine ⟨v'-v+2,by omega,?_⟩
  rw [SQ.seg_eq_map]
  have e : seg 2 b = seg 2 (2+(b-2)) := by rw [Nat.add_sub_cancel' hb]
  rw [e,SQ.seg_eq_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [← R.at (show 2+i < c by omega),show v-1-i = 2+(v-3-i) by omega,
    ← R'.at (show 2+(v-3-i) < c' by omega)]
  congr 1; omega

/-- Without supply at cut 3, constant runs of either parity are bounded, uniformly in the cut. -/
theorem bounded_runs (A : ¬ Supply 3 3) : ∃ R, (∀ u, ∃ i < R, (right^[i] u).bodd = false) ∧
    ∀ u ≥ 3, ∃ i < R, (left^[i] u).bodd = true := by
  have h1 : ∃ R, ∀ u, ∃ i < R, (right^[i] u).bodd = false := by
    by_contra! g
    exact A (tail_three (odd_runs fun r => by
      obtain ⟨u,hu⟩ := g r
      exact ⟨u,fun i hi => Bool.eq_true_of_not_eq_false (hu i hi)⟩))
  have h2 : ∃ R, ∀ u ≥ 3, ∃ i < R, (left^[i] u).bodd = true := by
    by_contra! g
    exact A (tail_three (Paired.step_one fun r => by
      obtain ⟨u,l,hu⟩ := g r
      exact ⟨u,l,fun i hi => Bool.eq_false_of_not_eq_true (hu i hi)⟩))
  obtain ⟨R1,h1⟩ := h1
  obtain ⟨R2,h2⟩ := h2
  exact ⟨max R1 R2,fun u => by
      obtain ⟨i,l,e⟩ := h1 u; exact ⟨i,lt_of_lt_of_le l (le_max_left _ _),e⟩,
    fun u hu => by obtain ⟨i,l,e⟩ := h2 u hu; exact ⟨i,lt_of_lt_of_le l (le_max_right _ _),e⟩⟩

/-- Along a persistent gap neither parity lasts R steps. -/
theorem gap_runs (A : ¬ Supply 3 3) (G : Good S M) : ∃ R, ∀ a b a' b', Nx S a b a' b' → M ≤ a →
    b < a' → ∀ c : Bool, ∃ i < R, (right^[i] b).bodd = c := by
  obtain ⟨R,h1,h2⟩ := bounded_runs A
  refine ⟨R,fun a b a' b' h l pos c => ?_⟩
  cases c with
  | false => exact h1 b
  | true =>
    have b4 := h.1.1.trans h.1.2.1
    obtain ⟨i,hi,e⟩ := h2 a' (by omega)
    refine ⟨i,hi,?_⟩
    have q := (kinds (run_on G h l pos i).2.2).1
    rw [q] at e
    simpa [Nat.bodd_add] using e

#print axioms tail_three
#print axioms odd_runs
#print axioms bounded_runs
#print axioms gap_runs
end Kol.Pairs
